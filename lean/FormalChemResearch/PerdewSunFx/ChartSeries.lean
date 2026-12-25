module

public import FormalChemResearch.PerdewSunFx.FiniteKernel
public import FormalChemResearch.PerdewSunFx.KernelCap

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Envelope Reciprocal Partition Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- Real-valued finite representation, without integration or trigonometric functions. -/
@[expose] def seriesValue (r w : ℝ) :=
  (factors.map fun row => (row.weight/(10:ℝ)^29) *
    pairSeries row ((1+r)/2) ((1-r)/2) w).sum

theorem kernel_series {r w : ℝ} (hr : r ∈ Ico 0 1) (hw : 0 < w) :
    G (w/(3*(1-r))) (w/(3*(1+r))) = seriesValue r w := by
  have h₁ := sub_pos.mpr hr.2
  have h₂ : 0 < 1+r := by linarith [hr.1]
  let x := w/(3*(1+r))
  let y := w/(3*(1-r))
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have ha : y/(x+y) = (1+r)/2 := by
    rw [div_eq_iff (by positivity)]
    unfold x y
    field_simp
    ring
  have hb : x/(x+y) = (1-r)/2 := by
    rw [div_eq_iff (by positivity)]
    unfold x y
    field_simp
    ring
  have he : 6*x*y/(x+y) = w := by
    rw [div_eq_iff (by positivity)]
    unfold x y
    field_simp
    ring
  change G y x = _
  unfold G superpose seriesValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  rw [row_series row hx hy,ha,hb,he,Nat.cast_pow,Nat.cast_ofNat]

@[expose] def score (r w z : ℝ) :=
  2*w/3 + (1-r)*(1+r)*(payment r w + payment (-r) w - (1+z))

theorem score_lower {r w z : ℝ} (hr : r ∈ Ico 0 1) (hw : 0 < w)
    (hz : seriesValue r w ≤ z) : score r w z ≤ margin r w := by
  rw [margin,kernel_series hr hw,score]
  have h : 0 ≤ (1-r)*(1+r) :=
    mul_nonneg (sub_nonneg.mpr hr.2.le) (by linarith [hr.1])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) h)

theorem exchange_of_series_scores
    (h : ∀ inv k c, Leaf inv k c → ∀ r u : ℝ, inside c r u → r ∈ Ico 0 1 → u ∈ Ioc 0 1 →
      let w := if inv then u⁻¹ else u
      (1+r)/w ≤ node lastKnot →
      ∃ z, seriesValue r w ≤ z ∧ 0 ≤ score r w z) :
    ExchangeBound (ENNReal.ofReal budget) := by
  apply exchange_of_margins
  intro inv k c hc r u hi hr hu w ht
  obtain ⟨z,hz,hp⟩ := h inv k c hc r u hi hr hu ht
  have hw : 0 < w := by
    have h₀ := hu.1
    unfold w
    split <;> positivity
  exact hp.trans (score_lower hr hw hz)

end
end FormalChemResearch.PerdewSunFx.D128
