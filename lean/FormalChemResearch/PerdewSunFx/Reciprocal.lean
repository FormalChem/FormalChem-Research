module

public import FormalChemResearch.PerdewSunFx.Bernstein
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section
namespace FormalChemResearch.PerdewSunFx.Reciprocal

open Set MeasureTheory Real
noncomputable section

@[expose] def node (n : ℕ) := n / (10^9 : ℝ)

@[expose] def piece (a : ℕ) (p : Panel) : ℝ → ℝ :=
  (Ioc (node a) (node p.right)).indicator
    (fun x => quintic p ((x-node a)/(node p.right-node a)))

theorem piece_nonneg (a : ℕ) (p : Panel) (x : ℝ) : 0 ≤ piece a p x := by
  apply indicator_nonneg _ x
  intro y hy
  have h := sub_pos.mpr (hy.1.trans_le hy.2)
  have hh := quintic_floor p 0 ((y-node a)/(node p.right-node a))
    (div_nonneg (sub_nonneg.mpr hy.1.le) h.le)
    ((div_le_one h).mpr (by linarith [hy.2]))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  simpa only [zero_div] using hh

theorem piece_integral (a : ℕ) (p : Panel) (ha : a < p.right) :
    IntegrableOn (piece a p) (Ioi 0) ∧
    (∫ t in Ioi 0, piece a p t) = (node p.right-node a)*(∫ t in (0:ℝ)..1, quintic p t) := by
  have h : node a < node p.right := by unfold node; gcongr
  have hc : Continuous (fun x => quintic p ((x-node a)/(node p.right-node a))) := by
    unfold quintic
    fun_prop
  have hi : IntegrableOn _ (Ioc (node a) (node p.right)) volume := hc.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  refine ⟨(hi.integrable_indicator measurableSet_Ioc).integrableOn,?_⟩
  have h₀ : 0 ≤ node a := by unfold node; positivity
  rw [piece, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc (node a) (node p.right) ⊆ Ioi 0 from
      fun _ ht => h₀.trans_lt ht.1), ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_comp_sub_right (fun x => quintic p (x / (node p.right - node a))),
    intervalIntegral.integral_comp_div (quintic p) (sub_ne_zero.mpr h.ne'),
    sub_self, zero_div, div_self (sub_ne_zero.mpr h.ne'), smul_eq_mul]

@[expose] def spline : ℕ → List Panel → ℝ → ℝ
  | _, [], _ => 0
  | a, p :: ps, x => piece a p x + spline p.right ps x

theorem spline_nonneg (ps : List Panel) (a : ℕ) (x : ℝ) : 0 ≤ spline a ps x := by
  induction ps generalizing a with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (piece_nonneg _ _ _) (ih _)

theorem spline_meas (ps : List Panel) (a : ℕ) : Measurable (spline a ps) := by
  induction ps generalizing a with
  | nil => exact measurable_const
  | cons p ps ih =>
    have hm : Measurable (piece a p) := by
      unfold piece quintic
      exact Measurable.indicator (by fun_prop) measurableSet_Ioc
    exact hm.add (ih _)

theorem spline_integral (ps : List Panel) (a n t m : ℕ)
    (h : accumulate a n ps = some (t,m)) :
    IntegrableOn (spline a ps) (Ioi 0) ∧
    (∫ x in Ioi 0, spline a ps x) = 9 * panelIntegral a ps := by
  induction ps generalizing a n with
  | nil => simp [spline, panelIntegral]
  | cons p ps ih =>
    rw [accumulate] at h
    split at h
    · rename_i hl
      obtain ⟨hi,he⟩ := piece_integral a p hl
      obtain ⟨hj,hf⟩ := ih _ _ h
      refine ⟨hi.add hj,?_⟩
      change (∫ x in Ioi 0, piece a p x + spline p.right ps x) = _
      rw [integral_add hi hj, he, hf, panelIntegral, node, node]
      ring
    · contradiction

@[expose] def chart (M : ℝ) (T : ℕ) (ps : List Panel) (t : ℝ) :=
  spline 0 ps t + (Ioi (node T)).indicator (fun z => M * z ^ (-3 : ℝ)) t

theorem chart_integral (M : ℝ) (ps : List Panel) (T m : ℕ) (ht : 0 < T)
    (h : accumulate 0 0 ps = some (T,m)) :
    IntegrableOn (chart M T ps) (Ioi 0) ∧
    (∫ t in Ioi 0, chart M T ps t) = 9 * panelIntegral 0 ps + M/(2*(node T)^2) := by
  obtain ⟨hi,he⟩ := spline_integral _ _ _ _ _ h
  have hn : 0 < node T := by unfold node; positivity
  have hr : IntegrableOn (fun x => M * x ^ (-3 : ℝ)) (Ioi (node T)) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hn).const_mul M
  have hj := (hr.integrable_indicator measurableSet_Ioi).integrableOn (s := Ioi (0:ℝ))
  refine ⟨hi.add hj,?_⟩
  unfold chart
  rw [integral_add hi hj, he, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hn.le), integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hn]
  norm_num [Real.rpow_neg hn.le]
  ring

@[expose] def witness (M : ℝ) (T : ℕ) (ps : List Panel) (x : ℝ) :=
  ((3*x)⁻¹)^3 * chart M T ps ((3*x)⁻¹)

theorem witness_meas (M : ℝ) (T : ℕ) (ps : List Panel) : Measurable (witness M T ps) := by
  have hh : Measurable (chart M T ps) :=
    (spline_meas ps 0).add (Measurable.indicator (by fun_prop) measurableSet_Ioi)
  unfold witness
  fun_prop

theorem witness_nonneg {M : ℝ} (hM : 0 ≤ M) (T : ℕ) (ps : List Panel)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ witness M T ps x := by
  refine mul_nonneg (by positivity) (add_nonneg (spline_nonneg _ _ _) ?_)
  apply indicator_nonneg _ _
  intro t ht
  have h : 0 ≤ t := (show 0 ≤ node T by unfold node; positivity).trans ht.le
  positivity

theorem witness_integral (M : ℝ) (ps : List Panel) (T m : ℕ) (ht : 0 < T)
    (h : accumulate 0 0 ps = some (T,m)) :
    IntegrableOn (fun x => x * witness M T ps x) (Ioi 0) ∧
    (∫ x in Ioi 0, x * witness M T ps x) = m / (54*10^45:ℝ) + M/(18*(node T)^2) := by
  obtain ⟨hi,he⟩ := chart_integral M ps T m ht h
  have ha := accumulation_sound _ _ _ _ _ h
  rw [Nat.cast_zero, zero_div, add_zero] at ha
  let H := chart M T ps
  let f := fun x : ℝ => (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) • H (x ^ (-1:ℝ))
  have hf : IntegrableOn f (Ioi 0) := (integrableOn_Ioi_comp_rpow_iff H (by norm_num :
    (-1:ℝ) ≠ 0)).mpr hi
  have h3 : 0 < (3:ℝ) := by norm_num
  have hfi := (integrableOn_Ioi_comp_mul_left_iff f 0 h3).mpr (by rwa [mul_zero])
  have heq (x : ℝ) : x * witness M T ps x = f (3*x) / 3 := by
    by_cases hx : x = 0
    · norm_num [hx, f, witness, Real.zero_rpow]
    unfold witness f H
    rw [Real.rpow_neg_one, show (-1:ℝ) - 1 = -((2:ℕ):ℝ) by norm_num,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
    field_simp
  simp_rw [heq]
  refine ⟨hfi.div_const _,?_⟩
  rw [integral_div, integral_comp_mul_left_Ioi f 0 h3, mul_zero, smul_eq_mul,
    show (∫ x in Ioi 0, f x) = ∫ x in Ioi 0, H x from integral_comp_rpow_Ioi H
      (by norm_num : (-1:ℝ) ≠ 0), he, ha]
  ring

end
end FormalChemResearch.PerdewSunFx.Reciprocal
