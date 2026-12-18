import Homogeneous
import BinaryKernel
import BinaryEdge

namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror
noncomputable section

def twiceLeft (n : ℕ) (a b : ℝ) :=
  (b^(n+3)-a^(n+3)-((n:ℝ)+3)*a^(n+2)*(b-a))/(b-a)^2

def twiceRight (n : ℕ) (a b : ℝ) :=
  (((n:ℝ)+3)*b^(n+2)*(b-a)-(b^(n+3)-a^(n+3)))/(b-a)^2

theorem repeated_pair (n : ℕ) {a b : ℝ} (h : a < b) :
    homog (n+1) ![a,a,b] = twiceLeft n a b ∧
    homog (n+1) ![a,b,b] = twiceRight n a b := by
  have e := homog_diff (n+2) ![a,b] 0 1
  change (b-a)*homog (n+2) ![a,b] =
    homog (n+3) (fun _ : Fin 1 => b) - homog (n+3) (fun _ : Fin 1 => a) at e
  have e' : (b-a)*homog (n+2) ![a,b] = b^(n+3)-a^(n+3) := by
    simpa [homog_const] using e
  have f := homog_diff (n+1) ![a,a,b] 0 2
  change (b-a)*homog (n+1) ![a,a,b] =
    homog (n+2) ![a,b] - homog (n+2) (fun _ : Fin 2 => a) at f
  have f' : (b-a)*homog (n+1) ![a,a,b] =
      homog (n+2) ![a,b] - ((n:ℝ)+3)*a^(n+2) := by
    simpa [homog_const] using f
  have g := homog_diff (n+1) ![a,b,b] 0 2
  change (b-a)*homog (n+1) ![a,b,b] =
    homog (n+2) (fun _ : Fin 2 => b) - homog (n+2) ![a,b] at g
  have g' : (b-a)*homog (n+1) ![a,b,b] =
      ((n:ℝ)+3)*b^(n+2) - homog (n+2) ![a,b] := by
    simpa [homog_const] using g
  have hn := sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')
  constructor
  · apply (eq_div_iff hn.ne').mpr
    linear_combination (b-a)*f' + e'
  · apply (eq_div_iff hn.ne').mpr
    linear_combination (b-a)*g' - e'

theorem mixed_homog (n : ℕ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    homog n ![a,a,b,c] = (twiceLeft n a c - twiceLeft n a b)/(c-b) ∧
    homog n ![a,b,b,c] = (twiceLeft n b c - twiceRight n a b)/(c-a) ∧
    homog n ![a,b,c,c] = (twiceRight n b c - twiceRight n a c)/(b-a) := by
  have hac := hab.trans hbc
  rw [← (repeated_pair n hab).1, ← (repeated_pair n hab).2,
    ← (repeated_pair n hac).1, ← (repeated_pair n hac).2,
    ← (repeated_pair n hbc).1, ← (repeated_pair n hbc).2]
  refine ⟨?_,?_,?_⟩
  · rw [eq_div_iff (sub_ne_zero.mpr hbc.ne'), mul_comm]
    exact homog_diff n ![a,a,b,c] 2 3
  · rw [eq_div_iff (sub_ne_zero.mpr hac.ne'), mul_comm]
    exact homog_diff n ![a,b,b,c] 0 3
  · rw [eq_div_iff (sub_ne_zero.mpr hab.ne'), mul_comm]
    exact homog_diff n ![a,b,c,c] 0 1

theorem scaled_kernel (n : ℕ) (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    6 * ((compositions n 4).card : ℝ) * deltaKernel n 4 ![a^4,b^4,c^4,d^4] =
    6 * homog n ![a^4,b^4,c^4,d^4] -
      (((n:ℝ)+1)*(n+2)*(n+3)) * (a*b*c*d)^n := by
  have prod : ∏ i, (![a^4,b^4,c^4,d^4] : Fin 4 → ℝ) i = (a*b*c*d)^4 := by
    simp [Fin.prod_univ_four,mul_pow]
  have hv : 0 ≤ a*b*c*d := by positivity
  rw [deltaKernel, prod, ← Real.rpow_natCast_mul hv,
    show ((4:ℕ):ℝ) * ((n:ℝ)/(4:ℕ)) = n by norm_num; ring, Real.rpow_natCast,
    ← choose3, mul_sub]
  congr 1
  unfold kappaKernel homog
  have := compositions_card_ne_zero n 4 (by decide)
  field_simp

end
end RefinedBMV.Phase5R5
