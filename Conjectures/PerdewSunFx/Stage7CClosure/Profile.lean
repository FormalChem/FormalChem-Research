import Stage7CClosure.Knots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Stage7C
open MeasureTheory

def Segment.left (s : Segment) : ℝ := s.a / 2^35
def Segment.right (s : Segment) : ℝ := s.b / 2^35

def Segment.line (s : Segment) (u : ℝ) : ℝ :=
  ((s.right - u) * (s.x / 2^48) + (u - s.left) * (s.y / 2^48)) / (s.right - s.left)

def Segment.value (s : Segment) :=
  (Set.Ioc s.left s.right).indicator s.line

def price (l : List Segment) (u : ℝ) := (l.map fun s => s.value u).sum

def profile (u : ℝ) : ℝ := if u = 0 then 51547063337317 / 140737488355328 else price segments u

theorem price_nonneg (l : List Segment) (u : ℝ) : 0 ≤ price l u := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    change 0 ≤ s.value u + price l u
    refine add_nonneg ?_ ih
    unfold Segment.value
    by_cases h : u ∈ Set.Ioc s.left s.right
    · rw [Set.indicator_of_mem h, Segment.line]
      exact div_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr h.2) (by positivity))
        (mul_nonneg (sub_nonneg.mpr h.1.le) (by positivity)))
        (sub_nonneg.mpr (h.1.le.trans h.2))
    · rw [Set.indicator_of_notMem h]

theorem profile_nonneg (u : ℝ) : 0 ≤ profile u := by
  unfold profile
  split
  · positivity
  · exact price_nonneg _ u

theorem Segment.lt {s : Segment} (h : s.a < s.b) : s.left < s.right :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem Segment.integral {s : Segment} (h : s.a < s.b) :
    IntegrableOn (fun u => u * s.value u) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), u * s.value u = (s.area : ℝ) / (6 * 2^118) := by
  have hab := Segment.lt h
  let f := fun u : ℝ => u * s.line u
  have hc : Continuous f := by unfold f Segment.line; fun_prop
  have hEq : (fun u => u * s.value u) = (Set.Ioc s.left s.right).indicator f := by
    funext u
    unfold Segment.value f
    by_cases hu : u ∈ Set.Ioc s.left s.right <;> simp [hu]
  rw [hEq]
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        (hc.intervalIntegrable _ _))).integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu =>
    Set.indicator_of_notMem (fun h' : u ∈ Set.Ioc s.left s.right =>
      hu ((show (0 : ℝ) ≤ s.left by unfold left; positivity).trans_lt h'.1)) f)]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab.le]
  let A : ℝ := ((s.y : ℝ) - s.x) / (2^48 * (s.right - s.left))
  let B : ℝ := (s.right * s.x - s.left * s.y) / (2^48 * (s.right - s.left))
  have he : f = fun u => A * u ^ 2 + B * u := by
    funext u
    unfold f line A B
    have hne := sub_ne_zero.mpr hab.ne'
    field_simp
    ring
  rw [he, intervalIntegral.integral_add
    ((show Continuous (fun u : ℝ => A * u^2) by fun_prop).intervalIntegrable ..)
    ((show Continuous (fun u : ℝ => B * u) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_id]
  unfold A B area
  rw [Nat.cast_mul, Nat.cast_sub h.le]
  push_cast
  have hne := sub_ne_zero.mpr hab.ne'
  field_simp
  unfold left right
  ring

theorem price_integral (l : List Segment) (hl : l.all (fun s => decide (s.a < s.b)) = true) :
    IntegrableOn (fun u => u * price l u) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), u * price l u = (moment l : ℝ) / (6 * 2^118) := by
  induction l with
  | nil => simp [price, moment]
  | cons s l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨h1,h2⟩ := Segment.integral hl.1
    obtain ⟨h3,h4⟩ := ih hl.2
    have e : (fun u => u * price (s::l) u) = fun u => u * s.value u + u * price l u := by
      funext u
      simp [price, mul_add]
    rw [e, integral_add h1 h3, h2, h4]
    exact ⟨h1.add h3, by simp [moment, add_div]⟩

theorem profile_integral :
    IntegrableOn (fun u => u * profile u) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), u * profile u = (momentN : ℝ) / (6 * 2^118) := by
  have e : (fun u => u * profile u) = fun u => u * price segments u := by
    funext u
    by_cases h : u = 0 <;> simp [profile, h]
  rw [e, ← moment_eq]
  exact price_integral segments segments_increasing

end Stage7C
