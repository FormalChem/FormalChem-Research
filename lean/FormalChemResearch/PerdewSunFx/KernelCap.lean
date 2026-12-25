module

public import FormalChemResearch.PerdewSunFx.WindowNorm
public import FormalChemResearch.PerdewSunFx.EnergyTotal
public import FormalChemResearch.PerdewSunFx.Margin128

public section
namespace FormalChemResearch.PerdewSunFx.D128

open MeasureTheory Real Set Envelope
open scoped ENNReal
noncomputable section

private theorem dilated_norm (r : Row) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * (a * orbital r (a*t))^2) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t * (a * orbital r (a*t))^2) = energyInt r / (16 * 10^44 : ℝ) := by
  let f := fun t => t * orbital r t ^ 2
  have eq (t) : t * (a * orbital r (a*t))^2 = a * f (a*t) := by unfold f; ring
  simp_rw [eq]
  refine ⟨Integrable.const_mul ((integrableOn_Ioi_comp_mul_left_iff f 0 ha).mpr ?_) a,?_⟩
  · rw [mul_zero]
    exact (energy_integral r).1
  · rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 ha,mul_zero,smul_eq_mul,
      mul_inv_cancel_left₀ ha.ne']
    exact (energy_integral r).2

theorem row_cap (r : Row) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (spectralWindow r).correction y x ≤ energyInt r / (16 * 10^44 : ℝ) := by
  rw [correction_integral r hx hy]
  let a := y/(x+y)
  let b := x/(x+y)
  let w := 6*x*y/(x+y)
  let f := fun t => a * orbital r (a*t)
  let g := fun t => b * orbital r (b*t)
  let h := fun t => t*f t*g t*sin (w*t)
  let d := fun t => (t*(f t)^2 + t*(g t)^2)/2
  have hf := dilated_norm r (show 0 < a by unfold a; positivity)
  have hg := dilated_norm r (show 0 < b by unfold b; positivity)
  have hd : IntegrableOn d (Ioi 0) := (hf.1.add hg.1).div_const _
  have dom : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖h t‖ ≤ d t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    unfold h d
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
    apply abs_le.mpr
    constructor <;> linarith only [mul_nonneg ht' (sq_nonneg (f t + g t)),
      mul_nonneg ht' (sq_nonneg (f t - g t))]
  have hi : IntegrableOn h (Ioi 0) := by
    apply hd.mono' _ dom
    unfold h f g orbital
    fun_prop
  refine (integral_mono_ae hi hd (dom.mono fun t ht => (le_norm_self _).trans ht)).trans_eq ?_
  unfold d f g
  rw [integral_div,integral_add hf.1 hg.1,hf.2,hg.2]
  ring

private theorem family_upper (rs : List Row) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    superpose spectralWindow Row.weight (10^29) rs y x ≤
      ((rs.map fun r => r.weight * energyInt r).sum:ℝ) / (16 * 10^73) := by
  induction rs with
  | nil => simp [superpose]
  | cons r rs ih =>
    unfold superpose at ih ⊢
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_div]
    refine add_le_add ?_ ih
    refine (mul_le_mul_of_nonneg_left (row_cap r hx hy) (by positivity :
      (0:ℝ) ≤ r.weight / (↑(10^29:ℕ):ℝ))).trans_eq ?_
    push_cast
    ring

theorem kernel_cap (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : 1 + G y x ≤ tailCap := by
  have h := family_upper factors hx (hx.trans_le hxy)
  rw [energy_total] at h
  exact add_le_add le_rfl h

theorem exchange_of_margins (h : ∀ inv k c, Leaf inv k c → Paid inv c) :
    ExchangeBound (ENNReal.ofReal budget) :=
  exchange_of_paid_leaves kernel_cap h

end
end FormalChemResearch.PerdewSunFx.D128
