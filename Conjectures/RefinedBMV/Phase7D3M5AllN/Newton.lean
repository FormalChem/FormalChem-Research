import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace RefinedBMV.Phase7H.Newton
noncomputable section
open MeasureTheory intervalIntegral Real Finset
set_option maxHeartbeats 1200000

def J (r : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  exp (r*t) * ∫ u in (0:ℝ)..t, exp (-r*u) * f u

theorem J_nonneg (r : ℝ) {f : ℝ → ℝ} (h : ∀ u, 0 ≤ u → 0 ≤ f u) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ J r f t := by
  exact mul_nonneg (exp_pos _).le (integral_nonneg ht
    (fun u hu => mul_nonneg (exp_pos _).le (h u hu.1)))

theorem J_continuous (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (J r f) := by
  have he : Continuous (fun u => exp (-r*u) * f u) := by fun_prop
  refine Continuous.mul (by fun_prop : Continuous (fun u => exp (r*u))) ?_
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (integral_hasDerivAt_right (he.intervalIntegrable 0 x)
    (he.stronglyMeasurableAtFilter _ _) he.continuousAt).continuousAt

theorem J_sum (r t : ℝ) {α : Type} (s : Finset α) (x : α → ℝ) (f : α → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    J r (fun u => ∑ i ∈ s, x i * f i u) t = ∑ i ∈ s, x i * J r (f i) t := by
  have h (i : α) (_ : i ∈ s) :
      IntervalIntegrable (fun u => x i * (exp (-r*u) * f i u)) volume 0 t :=
    (by fun_prop : Continuous (fun u => x i * (exp (-r*u) * f i u))).intervalIntegrable _ _
  unfold J
  simp_rw [Finset.mul_sum, mul_left_comm (exp (-r*_)) (x _)]
  rw [integral_finsetSum h, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

theorem exp_step (a r t : ℝ) :
    exp (a*t) = exp (r*t) + (a-r) * J r (fun u => exp (a*u)) t := by
  have hd (u : ℝ) (_ : u ∈ Set.uIcc 0 t) :
      HasDerivAt (fun z => exp ((a-r)*z)) ((a-r)*(exp (-r*u)*exp (a*u))) u := by
    apply ((hasDerivAt_id' u).const_mul (a-r)).exp.congr_deriv
    rw [← exp_add, show -r*u+a*u = (a-r)*u by ring]
    ring
  have he := integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun u => (a-r)*(exp (-r*u)*exp (a*u)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, mul_zero, exp_zero] at he
  unfold J
  rw [mul_left_comm (a-r), he, mul_sub, ← exp_add, show r*t+(a-r)*t = a*t by ring]
  ring

def basis : List ℝ → ℕ → ℝ → ℝ
  | [], _ => fun _ => 0
  | r :: _, 0 => fun t => exp (r*t)
  | r :: rs, k+1 => J r (basis rs k)

def factor (xs : List ℝ) (a : ℝ) (k : ℕ) : ℝ := ((xs.take k).map (a - ·)).prod

theorem basis_nonneg (xs : List ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ basis xs k t := by
  induction xs generalizing k t with
  | nil => simp [basis]
  | cons r rs ih =>
    cases k with
    | zero => exact (exp_pos _).le
    | succ k => exact J_nonneg r (fun _ h => ih k h) ht

theorem basis_continuous (xs : List ℝ) (k : ℕ) : Continuous (basis xs k) := by
  induction xs generalizing k with
  | nil => exact continuous_const
  | cons r rs ih =>
    cases k with
    | zero => simp only [basis]; fun_prop
    | succ k => exact J_continuous r (ih k)

theorem expand {xs : List ℝ} {a : ℝ} (ha : a ∈ xs) (t : ℝ) :
    exp (a*t) = ∑ k ∈ range xs.length, factor xs a k * basis xs k t := by
  induction xs generalizing t with
  | nil => simp at ha
  | cons r rs ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [factor, List.take_zero, List.map_nil, List.prod_nil, one_mul,
      List.take_succ_cons, List.map_cons, List.prod_cons, basis]
    rcases List.mem_cons.mp ha with e|h
    · simp [e]
    rw [exp_step a r, add_comm (exp (r*t))]
    have ee : (fun u => exp (a*u)) =
        fun u => ∑ k ∈ range rs.length, factor rs a k * basis rs k u := funext (ih h)
    rw [ee, J_sum r t _ _ _ (basis_continuous rs), mul_sum]
    simp only [factor, mul_assoc]

structure Atom where
  a : ℝ
  b : ℝ
  c : ℝ

def Covered (xs ys : List ℝ) (l : List Atom) : Prop :=
  ∀ z ∈ l, z.a ∈ xs ∧ z.b ∈ ys

def series (l : List Atom) (t u : ℝ) :=
  (l.map (fun z => z.c * exp (z.a*t) * exp (z.b*u))).sum

def pivot (xs ys : List ℝ) (l : List Atom) (k j : ℕ) :=
  (l.map (fun z => z.c * factor xs z.a k * factor ys z.b j)).sum

theorem two_axes (xs ys : List ℝ) (l : List Atom) (h : Covered xs ys l) (t u : ℝ) :
    series l t u = ∑ k ∈ range xs.length, ∑ j ∈ range ys.length,
      pivot xs ys l k j * basis xs k t * basis ys j u := by
  induction l with
  | nil => simp [series, pivot]
  | cons z zs ih =>
    obtain ⟨ha,hb⟩ := h z (by simp)
    have hc := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [series, pivot, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at hc ⊢
    rw [hc, expand ha t, expand hb u, Finset.mul_sum _ _ z.c, Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring

theorem series_nonneg (xs ys : List ℝ) (l : List Atom) (h : Covered xs ys l)
    (hp : ∀ k < xs.length, ∀ j < ys.length, 0 ≤ pivot xs ys l k j)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ series l t u := by
  rw [two_axes xs ys _ h]
  exact sum_nonneg fun k hk => sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (hp k (mem_range.mp hk) j (mem_range.mp hj))
      (basis_nonneg xs k ht)) (basis_nonneg ys j hu)

end
end RefinedBMV.Phase7H.Newton
