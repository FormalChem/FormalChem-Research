module

public import FormalChemResearch.PerdewSunFx.Laguerre

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Reciprocal Set Real
open scoped ENNReal
noncomputable section

@[expose] def floorCheck (p : Panel) : Bool :=
  [p.c₀,p.c₁,p.c₂,p.c₃,p.c₄,p.c₅].all (fun v => 3*10^20 ≤ v)

theorem floors_checked : panels.all floorCheck = true := by decide +kernel

private theorem spline_floor (ps : List Panel) {l n m : ℕ}
    (ok : accumulate l n ps = some (lastKnot,m)) (floors : ps.all floorCheck = true)
    {t : ℝ} (ht : node l < t) (hu : t ≤ node lastKnot) :
    3*10^20 / (10:ℝ)^36 ≤ spline l ps t := by
  induction ps generalizing l n with
  | nil =>
    simp [accumulate] at ok
    exact ((not_lt.mpr hu) (ok.1 ▸ ht)).elim
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at floors
    rw [spline]
    by_cases h : t ≤ node p.right
    · have h₀ := sub_pos.mpr (ht.trans_le h)
      refine le_add_of_le_of_nonneg ?_ (spline_nonneg _ _ _)
      rw [piece,indicator_of_mem (show t ∈ Ioc (node l) (node p.right) from ⟨ht,h⟩)]
      have f := floors.1
      simp only [floorCheck,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq] at f
      apply quintic_floor _ _ _ (div_nonneg (sub_nonneg.mpr ht.le) h₀.le)
        ((div_le_one h₀).mpr (by linarith))
      all_goals exact_mod_cast (by tauto)
    · rw [accumulate] at ok
      split at ok
      · exact le_add_of_nonneg_of_le (piece_nonneg _ _ _) (ih ok floors.2 (lt_of_not_ge h))
      · contradiction

@[expose] def cutoff := (3 * node lastKnot)⁻¹

theorem cutoff_pos : 0 < cutoff := by unfold cutoff node lastKnot; positivity

theorem small_radius {x : ℝ} (hx : 0 < x) (h : x < cutoff) : tailCap ≤ g x := by
  have hn : 0 < node lastKnot := by unfold node lastKnot; positivity
  have ht : node lastKnot < (3*x)⁻¹ := by
    rw [cutoff,lt_inv_comm₀ hx (by positivity)] at h
    rw [lt_inv_comm₀ hn (by positivity)]
    field_simp at h ⊢
    linarith
  rw [g,witness,chart,indicator_of_mem (show (3*x)⁻¹ ∈ Ioi (node lastKnot) from ht),
    Real.rpow_neg (by positivity),Real.rpow_ofNat,mul_add]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (spline_nonneg ..)) ?_
  exact le_of_eq (by field_simp)

theorem large_radius {x : ℝ} (h : cutoff ≤ x) :
    2*tailCap*cutoff^3 ≤ x^3 * g x := by
  have hx := cutoff_pos.trans_le h
  have ht : (3*x)⁻¹ ≤ node lastKnot := by
    have hn : 0 < node lastKnot := by unfold node lastKnot; positivity
    unfold cutoff at h
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at h ⊢
    linarith
  have he := spline_floor panels (n := 0) (l := 0) (m := numerator) profile_mass.2 floors_checked
    (by simp [node]; positivity) ht
  rw [g,witness,chart,indicator_of_notMem (show (3*x)⁻¹ ∉ Ioi (node lastKnot) from not_lt.mpr ht),
    add_zero,← mul_assoc,← mul_pow,show x*(3*x)⁻¹ = 1/3 by field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  unfold cutoff node lastKnot tailCap weightedNorm
  norm_num

theorem low_control {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (h : x < cutoff)
    (hc : 1 + G y x ≤ tailCap) :
    2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y := by
  have hy := hx.trans_le hxy
  have hm : 0 ≤ tailCap := by unfold tailCap; positivity
  refine (mul_le_mul_of_nonneg_left (show 1 + G y x - x - y ≤ tailCap by linarith)
    (by positivity : 0 ≤ 2*x^3*y^3)).trans ?_
  rcases lt_or_ge y cutoff with h'|h'
  · nlinarith only [mul_nonneg hm (sq_nonneg (x^3-y^3)),
      mul_le_mul_of_nonneg_left (small_radius hx h) (pow_nonneg hx.le 6),
      mul_le_mul_of_nonneg_left (small_radius hy h') (pow_nonneg hy.le 6)]
  · have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h.le 3)
      (by positivity : 0 ≤ 2*tailCap)).trans (large_radius h')
    have hf := hm.trans (small_radius hx h)
    nlinarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hy.le 3),
      mul_nonneg (pow_nonneg hx.le 6) hf]

theorem exchange_of_truncated_chart
    (cap : ∀ x y, 0 < x → x ≤ y → 1 + G y x ≤ tailCap)
    (boxes : ∀ x y, cutoff ≤ x → x ≤ y → x+y < tailCap →
      2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y) :
    ExchangeBound (ENNReal.ofReal budget) := by
  apply exchange_of_chart G correction_symmetric correction_positive cap
  intro x y hx hxy hu
  rcases lt_or_ge x cutoff with h|h
  · exact low_control hx hxy h (cap x y hx hxy)
  · exact boxes x y h hxy hu

end
end FormalChemResearch.PerdewSunFx.D128
