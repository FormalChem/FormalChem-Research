module

public import FormalChemResearch.PerdewSunFx.Control
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open MeasureTheory Set

abbrev Knot := ℕ × ℕ

@[expose] def quadrature (a : Knot) : List Knot → Option ℕ
  | [] => some 0
  | b :: bs => if a.1 < b.1 then
    (quadrature b bs).map fun m => m + (b.1 - a.1) *
      ((2*a.1+b.1)*a.2 + (a.1+2*b.1)*b.2)
    else none

noncomputable section

@[expose] def segment (l r p q : ℝ) : ℝ → ℝ :=
  (Ico l r).indicator fun x => ((r-x)*p + (x-l)*q)/(r-l)

theorem segment_integral {l r p q : ℝ} (hl : 0 ≤ l) (h : l < r) :
    IntegrableOn (fun x => x * segment l r p q x) (Ioi 0) ∧
    (∫ x in Ioi 0, x * segment l r p q x) =
      (r-l)*((2*l+r)*p+(l+2*r)*q)/6 := by
  let f := fun x : ℝ => x * (((r-x)*p+(x-l)*q)/(r-l))
  have hc : Continuous f := by unfold f; fun_prop
  have he : (fun x => x * segment l r p q x) = (Ico l r).indicator f := by
    funext x
    by_cases hx : x ∈ Ico l r <;> simp [segment, f, hx]
  rw [he]
  have hi : IntegrableOn f (Ico l r) := (hc.integrableOn_Icc (a := l) (b := r)).mono_set Ico_subset_Icc_self
  refine ⟨(hi.integrable_indicator measurableSet_Ico).integrableOn, ?_⟩
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (show Ico l r ⊆ Ici 0 from fun _ hx => hl.trans hx.1),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le]
  have eq (x : ℝ) : f x = (x * (r*p-l*q) + x^2 * (q-p))/(r-l) := by
    unfold f
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    integral_id,integral_pow]
  · norm_num
    field_simp
    ring
  · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  · exact ((continuous_id.pow 2).mul continuous_const).intervalIntegrable _ _

@[expose] def curve (a : Knot) : List Knot → ℝ → ℝ
  | [], _ => 0
  | b :: bs, x => segment (a.1/131072) (b.1/131072) (a.2/10^6) (b.2/10^6) x +
      curve b bs x

theorem curve_measurable (a : Knot) (bs : List Knot) : Measurable (curve a bs) := by
  induction bs generalizing a with
  | nil => exact measurable_const
  | cons b bs ih =>
    apply Measurable.add _ (ih b)
    exact Measurable.indicator (by fun_prop) measurableSet_Ico

theorem curve_nonnegative (a : Knot) (bs : List Knot) (x : ℝ) : 0 ≤ curve a bs x := by
  induction bs generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [curve]
    refine add_nonneg (indicator_nonneg ?_ x) (ih b)
    intro y hy
    have h₁ := sub_nonneg.mpr hy.1
    have h₂ := sub_nonneg.mpr hy.2.le
    have h₃ := sub_nonneg.mpr (hy.1.trans hy.2.le)
    positivity

theorem quadrature_sound (bs : List Knot) (a : Knot) (m : ℕ) (h : quadrature a bs = some m) :
    IntegrableOn (fun x => x * curve a bs x) (Ioi 0) ∧
    (∫ x in Ioi 0, x * curve a bs x) = m / (6*131072^2*10^6 : ℝ) := by
  induction bs generalizing a m with
  | nil =>
    simp [quadrature] at h
    simp [curve,← h]
  | cons b bs ih =>
    rw [quadrature] at h
    split at h
    · rename_i hab
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp h
      have hr : (a.1 : ℝ)/131072 < b.1/131072 := by gcongr
      obtain ⟨hi,he⟩ := segment_integral (p := a.2/10^6) (q := b.2/10^6)
        (by positivity) hr
      obtain ⟨hj,hf⟩ := ih b n hn
      simp_rw [curve, mul_add]
      refine ⟨hi.add hj, ?_⟩
      rw [integral_add hi hj, he,hf]
      push_cast [Nat.cast_sub hab.le]
      ring
    · contradiction

end
end FormalChemResearch.PerdewSunFx.Sub120
