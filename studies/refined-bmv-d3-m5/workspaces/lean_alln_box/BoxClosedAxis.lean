import BoxFastAxisData
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic

namespace RefinedBMV.AllNCubic.Interior
open Finset Function

def boxBinomialDifference (r b : ℤ) (k d u : ℕ) : ℤ :=
  ∑ i ∈ range (d+1), (-1)^i*(Nat.fast_choose d i:ℤ)*(r-3*b*((u+i:ℕ):ℤ))^k

theorem box_binomial_difference_eq (r b : ℤ) (k d u : ℕ) :
    boxBinomialDifference r b k d u = boxDifferenceWord r b k d u := by
  let f (i : ℕ) : ℤ := (r-3*b*(i:ℤ))^k
  have F (n v : ℕ) : boxDifferenceWord r b k n v = (-1)^n*(fwdDiff (1:ℕ))^[n] f v := by
    induction n generalizing v with
    | zero => simp [boxDifferenceWord,f]
    | succ n ih =>
      simp only [boxDifferenceWord,ih,iterate_succ_apply',fwdDiff,pow_succ]
      ring
  rw [F,fwdDiff_iter_eq_sum_shift,mul_sum]
  unfold boxBinomialDifference
  apply sum_congr rfl; intro i hi
  have hu := Nat.le_of_lt_succ (mem_range.mp hi)
  have one : (-1:ℤ)^(d-i)*(-1)^(d-i)=1 := by rw [←mul_pow]; norm_num
  have sign : (-1:ℤ)^d*(-1)^(d-i)=(-1)^i := by
    have splitpow : (-1:ℤ)^i*(-1)^(d-i)=(-1)^d := by
      rw [←pow_add,Nat.add_sub_cancel' hu]
    rw [←splitpow,mul_assoc,one,mul_one]
  simp only [nsmul_eq_mul,mul_one,zsmul_eq_mul,←Nat.choose_eq_fast_choose,f,Int.cast_id]
  linear_combination -((d.choose i:ℤ)*(r-3*b*((u+i:ℕ):ℤ))^k)*sign

end RefinedBMV.AllNCubic.Interior
