import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Coefficientwise majorization of the complete ε-polynomial for one (β,q) order. -/
def BoxMajorizes (m p : Polynomial R) := ∀ j, |p.coeff j| ≤ m.coeff j

theorem box_majorizes_mul {a b p q : Polynomial R} (ha : BoxMajorizes a p)
    (hb : BoxMajorizes b q) : BoxMajorizes (a*b) (p*q) := by
  intro j
  rw [coeff_mul,coeff_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

theorem box_majorizes_add {a b p q : Polynomial R} (ha : BoxMajorizes a p)
    (hb : BoxMajorizes b q) : BoxMajorizes (a+b) (p+q) := fun j => by
  rw [coeff_add,coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (ha j) (hb j))

/-- Propagate absolute coefficient errors and absolute approximate input
coefficients separately; evaluating the resulting majorant at one gives the
outward product-rounding bound. -/
theorem box_majorizes_product_error {a b ea eb p q dp dq : Polynomial R}
    (hp : BoxMajorizes a p) (hq : BoxMajorizes b q) (hdp : BoxMajorizes ea dp)
    (hdq : BoxMajorizes eb dq) :
    BoxMajorizes ((a+ea)*(b+eb)-a*b) ((p+dp)*(q+dq)-p*q) := by
  rw [show (a+ea)*(b+eb)-a*b = a*eb+ea*b+ea*eb by ring,
      show (p+dp)*(q+dq)-p*q = p*dq+dp*q+dp*dq by ring]
  exact box_majorizes_add (box_majorizes_add (box_majorizes_mul hp hdq) (box_majorizes_mul hdp hq))
    (box_majorizes_mul hdp hdq)

theorem box_majorant_bounds_prefix_mass {m p : Polynomial R} (hm : BoxMajorizes m p) (d : ℕ) :
    (∑ j ∈ range (d+1), |p.coeff j|) ≤ m.eval 1 := by
  let n := max d m.natDegree + 1
  have hd : d+1 ≤ n := Nat.succ_le_succ (le_max_left ..)
  have hdeg : m.natDegree < n := Nat.lt_succ_of_le (le_max_right ..)
  rw [eval_eq_sum_range' hdeg]
  simp only [one_pow,mul_one]
  exact (sum_le_sum fun j _ => hm j).trans <|
    sum_le_sum_of_subset_of_nonneg (range_mono hd) (fun j _ _ => (abs_nonneg _).trans (hm j))

theorem box_majorizes_sub {a b p q : Polynomial R} (ha : BoxMajorizes a p)
    (hb : BoxMajorizes b q) : BoxMajorizes (a+b) (p-q) := fun j => by
  rw [coeff_add,coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (ha j) (hb j))

theorem box_majorizes_sum {ι : Type*} (s : Finset ι) (a p : ι → Polynomial R)
    (h : ∀ i ∈ s, BoxMajorizes (a i) (p i)) :
    BoxMajorizes (∑ i ∈ s, a i) (∑ i ∈ s, p i) := by
  intro j
  rw [finsetSum_coeff,finsetSum_coeff]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => h i hi j)

theorem box_majorant_bounds_coeff {m p : Polynomial R} (hm : BoxMajorizes m p) (i : ℕ) :
    |p.coeff i| ≤ m.eval 1 :=
  (single_le_sum (f := fun j => |p.coeff j|) (fun j _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self i))).trans
    (box_majorant_bounds_prefix_mass hm i)

theorem box_majorizes_const (c : R) : BoxMajorizes (C |c|) (C c) := by
  intro i
  by_cases h : i=0 <;> simp [coeff_C,h]

theorem box_majorizes_X_pow (n : ℕ) : BoxMajorizes (X^n : Polynomial R) (X^n) := by
  intro i
  by_cases h : i=n <;> simp [coeff_X_pow,h,eq_comm]

end RefinedBMV.AllNCubic.Interior
