module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Parity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

open Parity

theorem splitWeight_bound (s : ℝ) (i : Bool) (x : Space) : |splitWeight s i x| ≤ 1 := by
  rw [splitWeight,abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

theorem splitB_valid (s : ℝ) (w : Orb) : Valid (splitWeight s) w :=
  valid_bounded _ (fun i => measurable_const.div
    (measurable_const.add ((root_cont i).measurable.pow_const 2)))
    (by simp [root_neg]) (splitWeight_bound s) w

theorem splitB_wt (s : ℝ) {w : Orb} (hw : wt w) : wt (splitB s w) := by
  have hi (i) : MemLp (fun x => ‖x‖ • ((splitWeight s i x : ℂ) * part i w x)) 2 := by
    have hp := part_wt i hw
    refine MemLp.of_le hp (continuous_norm.aestronglyMeasurable.smul
      ((splitB_valid s w).2 i).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (splitWeight_bound s i x)) (abs_nonneg _)
  refine (memLp_congr_ae ?_).mp ((hi false).add (hi true))
  filter_upwards [(splitB_valid s w).eval] with x hx
  simp only [Pi.add_apply,splitB,hx,raw,smul_add]

private theorem split_scalar (s d : ℝ) (hs : 0 < s) (v : ℂ) :
    d^2 * ‖((s^2 / (s^2+d^2) : ℝ) : ℂ) * v‖^2 / s^2 +
      ‖v - ((s^2 / (s^2+d^2) : ℝ) : ℂ) * v‖^2 = interpWeight s d * ‖v‖^2 := by
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,interpWeight]
  field_simp
  ring

theorem interpolation_input (w : Orb) (hw : wt w) (s : ℝ) (hs : 0 < s) :
    wt (splitB s w) ∧ wt (w - splitB s w) ∧
    B2 (splitB s w) / s^2 + ‖w - splitB s w‖^2 = interpIn s w := by
  have hu := splitB_wt s hw
  refine ⟨hu,wt_sub hw hu,?_⟩
  let u := splitB s w
  have he (i : Bool) :
      (∫ x, root i x^2 * ‖part i u x‖^2) / s^2 + ‖part i (w-u)‖^2 =
      ∫ x, interpWeight s (root i x) * ‖part i w x‖^2 := by
    rw [lp_norm_sq,← integral_div,← integral_add ((B2_integrable hu i).div_const _)
      (Lp.memLp _).norm.integrable_sq,Parity.sub]
    apply integral_congr_ae
    filter_upwards [(splitB_valid s w).component i, Lp.coeFn_sub (part i w) (part i u)] with x hx hy
    rw [hy,Pi.sub_apply]
    change part i u x = _ at hx
    rw [hx]
    exact split_scalar s (root i x) hs _
  rw [B2_integral hu,Parity.mass (w - splitB s w),interpIn,← he false,← he true]
  unfold u
  ring

end
end AtomicIonization.Unconditional
