module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.Localization.CutCombinatorics

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/Localization/RadialCut.lean (Apache-2.0). Imports narrowed. -/



namespace OAI

noncomputable section

section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Classical ContDiff
namespace Coulomb

def cutSeed (x : Space) : ℝ := Real.smoothTransition ((4-‖x‖^2)/3)
lemma cutSeed_smooth : ContDiff ℝ ∞ cutSeed := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)
lemma cutSeed_one (x : Space) (hx : ‖x‖ ≤ 1) : cutSeed x=1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]
lemma cutSeed_zero (x : Space) (hx : 2 ≤ ‖x‖) : cutSeed x=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg x]
lemma cutSeed_compact : HasCompactSupport cutSeed := by
  apply HasCompactSupport.intro (K := Metric.closedBall 0 2) (isCompact_closedBall 0 2)
  intro x hx
  exact cutSeed_zero x (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using le_of_lt (show 2 < ‖x‖ by simpa using hx))

lemma cutSeed_derivative_bounded : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖fderiv ℝ cutSeed x‖ ≤ C := by
  obtain ⟨B,hB⟩ := (cutSeed_compact.fderiv ℝ).exists_bound_of_continuous
    (cutSeed_smooth.continuous_fderiv (by simp))
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x => (hB x).trans (le_max_left _ _)⟩
def cutSeedDerivativeBound : ℝ := Classical.choose cutSeed_derivative_bounded
lemma cutSeedDerivativeBound_pos : 0 < cutSeedDerivativeBound := (Classical.choose_spec cutSeed_derivative_bounded).1
lemma norm_cutSeed_derivative (x : Space) : ‖fderiv ℝ cutSeed x‖ ≤ cutSeedDerivativeBound :=
  (Classical.choose_spec cutSeed_derivative_bounded).2 x

def cutAngle (y : Space) (r : ℝ) (x : Space) : ℝ := (Real.pi/2)*cutSeed (r⁻¹ • (x-y))
lemma cutAngle_smooth (y : Space) (r : ℝ) : ContDiff ℝ ∞ (cutAngle y r) := by
  have ht : ContDiff ℝ ∞ (fun x : Space => r⁻¹ • (x-y)) := by fun_prop
  exact contDiff_const.mul (cutSeed_smooth.comp ht)
lemma cutAngle_fderiv (y : Space) (r : ℝ) (x v : Space) :
    fderiv ℝ (cutAngle y r) x v = (Real.pi/2)*r⁻¹*fderiv ℝ cutSeed (r⁻¹ • (x-y)) v := by
  have ht : HasFDerivAt (fun x : Space => r⁻¹ • (x-y))
      (r⁻¹ • (ContinuousLinearMap.id ℝ Space)) x := by
    convert ((hasFDerivAt_id x).sub_const y).const_smul r⁻¹ using 1
    rfl
  have h := (((cutSeed_smooth.differentiable (by simp) _).hasFDerivAt.comp x ht).const_mul (Real.pi/2)).fderiv
  have hh : fderiv ℝ (cutAngle y r) x =
      (Real.pi/2) • ((fderiv ℝ cutSeed (r⁻¹ • (x-y))).comp (r⁻¹ • ContinuousLinearMap.id ℝ Space)) := by
    convert h using 1
    rfl
  rw [hh]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul]
  ring

def radialCut (y : Space) (r : ℝ) (l : Fin 2) (x : Space) : ℝ :=
  if l=0 then Real.sin (cutAngle y r x) else Real.cos (cutAngle y r x)
lemma radialCut_smooth (y : Space) (r : ℝ) (l : Fin 2) : ContDiff ℝ ∞ (radialCut y r l) := by
  unfold radialCut
  split_ifs
  · exact (cutAngle_smooth y r).sin
  · exact (cutAngle_smooth y r).cos
lemma radialCut_partition (y : Space) (r : ℝ) (x : Space) :
    ∑ l : Fin 2, radialCut y r l x ^ 2 = 1 := by
  simp [Fin.sum_univ_two,radialCut]
lemma radialCut_core_zero (y : Space) {r : ℝ} (hr : 0 < r) (x : Space) (hx : ‖x-y‖ ≤ r) :
    radialCut y r 1 x=0 := by
  have hs : ‖r⁻¹ • (x-y)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_one₀ hr).2 hx
  simp [radialCut,cutAngle,cutSeed_one _ hs,Real.cos_pi_div_two]
lemma radialCut_out_zero (y : Space) {r : ℝ} (hr : 0 < r) (x : Space) (hx : 2*r ≤ ‖x-y‖) :
    radialCut y r 0 x=0 := by
  have hs : 2 ≤ ‖r⁻¹ • (x-y)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (le_inv_mul_iff₀ hr).2 (by simpa only [mul_comm] using hx)
  simp [radialCut,cutAngle,cutSeed_zero _ hs]

def radialCutCoefficient : ℝ := (Real.pi/2)*cutSeedDerivativeBound
lemma radialCutCoefficient_pos : 0 < radialCutCoefficient := by
  exact mul_pos (by positivity) cutSeedDerivativeBound_pos
lemma radialCut_derivative_bound (y : Space) {r : ℝ} (hr : 0 < r) (l : Fin 2)
    (b : Fin 3) (x : Space) :
    |fderiv ℝ (radialCut y r l) x (EuclideanSpace.single b 1)| ≤ radialCutCoefficient/r := by
  have hb : |fderiv ℝ (cutAngle y r) x (EuclideanSpace.single b 1)| ≤ radialCutCoefficient/r := by
    rw [cutAngle_fderiv,abs_mul,abs_of_pos (mul_pos (by positivity) (inv_pos.mpr hr))]
    have H := ((fderiv ℝ cutSeed (r⁻¹ • (x-y))).le_opNorm (EuclideanSpace.single b 1)).trans
      (mul_le_mul_of_nonneg_right (norm_cutSeed_derivative _) (norm_nonneg _))
    simp only [PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] at H
    calc
      _ ≤ (Real.pi/2)*r⁻¹*cutSeedDerivativeBound := mul_le_mul_of_nonneg_left H (by positivity)
      _ = radialCutCoefficient/r := by unfold radialCutCoefficient; ring
  unfold radialCut
  split_ifs
  · rw [fderiv_sin ((cutAngle_smooth y r).differentiable (by simp) x)]
    simp only [smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using hb)
  · rw [fderiv_cos ((cutAngle_smooth y r).differentiable (by simp) x)]
    simp only [smul_apply,smul_eq_mul,abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hb)

end Coulomb

end
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Classical ContDiff Topology
namespace Coulomb

end Coulomb

end

end OAI
