module

public import FormalChemResearch.PerdewSunFx.Cover128

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Partition Reciprocal Set
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 2400000

/-- Contributions normalized by twice the product of the cubed radii. -/
@[expose] def payment (r w : ℝ) :=
  ((1-r)/w)^3 * chart tailCap lastKnot panels ((1+r)/w) / 2

@[expose] def margin (r w : ℝ) :=
  2*w/3 + (1-r)*(1+r)*(payment r w + payment (-r) w -
    (1 + G (w/(3*(1-r))) (w/(3*(1+r)))))

theorem margin_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    margin ((y-x)/(x+y)) (6*x*y/(x+y)) =
      2 * (x^6*g x + y^6*g y - 2*x^3*y^3*(1 + G y x - x - y)) / ((x+y)^2*x^2*y^2) := by
  let r := (y-x)/(x+y)
  let w := 6*x*y/(x+y)
  have e₁ : 1-r = 2*x/(x+y) := by unfold r; field_simp; ring
  have e₂ : 1+r = 2*y/(x+y) := by unfold r; field_simp; ring
  have e₃ : (1-r)/w = (3*y)⁻¹ := by rw [e₁]; unfold w; field_simp; ring
  have e₄ : (1+r)/w = (3*x)⁻¹ := by rw [e₂]; unfold w; field_simp; ring
  have e₅ : w/(3*(1-r)) = y := by rw [e₁]; unfold w; field_simp; ring
  have e₆ : w/(3*(1+r)) = x := by rw [e₂]; unfold w; field_simp; ring
  change margin r w = _
  rw [margin,payment,payment,sub_neg_eq_add,← sub_eq_add_neg,e₃,e₄,e₅,e₆,e₁,e₂]
  unfold g witness w
  field_simp
  ring

/-- Only admissible points in each terminal are needed. The frequency is stored
on the unit interval, with one bit selecting its reciprocal. -/
@[expose] def Paid (inv : Bool) (b : Box) : Prop :=
  ∀ r u : ℝ, inside b r u → r ∈ Ico 0 1 → u ∈ Ioc 0 1 →
    let w := if inv then u⁻¹ else u
    (1+r)/w ≤ node lastKnot → 0 ≤ margin r w

theorem exchange_of_paid_leaves
    (cap : ∀ x y, 0 < x → x ≤ y → 1 + G y x ≤ tailCap)
    (paid : ∀ inv k c, Leaf inv k c → Paid inv c) :
    ExchangeBound (ENNReal.ofReal budget) := by
  refine exchange_of_truncated_chart cap ?_
  intro x y hx hxy _
  have hp := cutoff_pos.trans_le hx
  have hq := hp.trans_le hxy
  obtain ⟨inv,k,c,u,hc,he,hu,ht,hw⟩ := pair_covered hp hxy
  have hr : (y-x)/(x+y) ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hxy) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have h := paid inv k c hc _ _ he hr ⟨hu,ht⟩
  dsimp only at h
  rw [hw, margin_identity hp hq, show (1 + (y-x)/(x+y))/(6*x*y/(x+y)) = (3*x)⁻¹ by
    field_simp; ring] at h
  have hn : 0 < node lastKnot := by unfold node lastKnot; positivity
  have h₀ : (3*x)⁻¹ ≤ node lastKnot := by
    unfold cutoff at hx
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at hx ⊢
    linarith
  have hm := h h₀
  rw [le_div_iff₀ (by positivity),zero_mul] at hm
  linarith only [hm]

end
end FormalChemResearch.PerdewSunFx.D128
