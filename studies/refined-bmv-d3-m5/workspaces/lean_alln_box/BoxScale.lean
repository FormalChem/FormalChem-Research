import BoxMajorants

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

def boxScalePlane (s r t : ℚ) (p : ℕ → ℕ → Polynomial ℚ) (k l : ℕ) :=
  C (s*r^k*t^l) * p k l

theorem box_scale_cauchy (s z r t : ℚ) (a b : ℕ → ℕ → Polynomial ℚ) (k l : ℕ) :
    boxPolyCauchy (boxScalePlane s r t a) (boxScalePlane z r t b) k l =
      boxScalePlane (s*z) r t (boxPolyCauchy a b) k l := by
  simp only [boxScalePlane,boxPolyCauchy,mul_sum]
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  have hp (u : ℚ) (i k : ℕ) (hk : i ≤ k) : u^k = u^i*u^(k-i) := by
    rw [← pow_add,Nat.add_sub_cancel' hk]
  rw [hp r i k (Nat.le_of_lt_succ (mem_range.mp hi)),hp t j l (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp only [map_mul]
  ring

theorem box_scale_triple (s r t : ℚ) (a b : ℕ → ℕ → Polynomial ℚ) (k l : ℕ) :
    boxPolyCauchy (boxPolyCauchy (boxScalePlane s r t a) (boxScalePlane s r t a))
        (boxScalePlane s r t b) k l =
      boxScalePlane (s^3) r t (boxPolyCauchy (boxPolyCauchy a a) b) k l := by
  have h : boxPolyCauchy (boxScalePlane s r t a) (boxScalePlane s r t a) =
      boxScalePlane (s*s) r t (boxPolyCauchy a a) := by funext i j; exact box_scale_cauchy .. 
  rw [h,box_scale_cauchy,show s*s*s = s^3 by ring]

end
end RefinedBMV.AllNCubic.Interior
