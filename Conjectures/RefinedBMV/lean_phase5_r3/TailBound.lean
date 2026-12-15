import Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


def taylorMajor (r : ℝ) (k : ℕ) : ℝ := r^k / k.factorial * (k : ℝ)^7

theorem taylor_ratio {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 1/4) (hk : 3 ≤ k) :
    taylorMajor r (k+1) ≤ taylorMajor r k * (1/2) := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have e : ((k : ℝ)+1)^7 ≤ ((4/3 : ℝ) * k)^7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  have h' : r * ((k : ℝ)+1)^7 ≤ ((k : ℝ)+1) * ((k : ℝ)^7 * (1/2)) := by
    refine (mul_le_mul hR e (by positivity) (by norm_num)).trans ?_
    rw [mul_pow]
    have ha : (1/4 : ℝ) * (4/3)^7 ≤ ((k : ℝ)+1)*(1/2) := by linarith
    linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (k : ℝ)^7)]
  rw [taylorMajor, taylorMajor, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  have hmul := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ r^k)
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)+1 by positivity)
  linarith only [hmul]

theorem taylor_geometric {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 1/4) (i : ℕ) :
    taylorMajor r (i+3) ≤ (729 * r^3 / 2) * (1/2)^i := by
  induction i with
  | zero =>
    norm_num [taylorMajor, Nat.factorial]
    linarith
  | succ i ih =>
    rw [show i+1+3 = i+3+1 by omega, pow_succ (1/2 : ℝ), ← mul_assoc]
    exact (taylor_ratio hr hR (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem series_tail_lower (f : ℕ → ℝ) {r L z : ℝ} (hr : 0 ≤ r) (hR : r ≤ 1/4)
    (hL : 0 ≤ L) (hs : HasSum (fun k => r^k / k.factorial * f k) z)
    (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1)
    (h : ∀ k : ℕ, 3 ≤ k → -(L * (k : ℝ)^7) ≤ f k) :
    r^2 / 2 * f 2 - 729 * r^3 * L ≤ z := by
  have ht := (hasSum_nat_add_iff' 3).mpr hs
  have hh : ∀ i : ℕ, -(729 * r^3 / 2 * L) * (1/2)^i ≤
      r^(i+3) / (i+3).factorial * f (i+3) := by
    intro i
    have hn := mul_le_mul_of_nonneg_left (h (i+3) (by omega)) (by positivity :
      0 ≤ r^(i+3) / ((i+3).factorial : ℝ))
    have hg := mul_le_mul_of_nonneg_right (taylor_geometric hr hR i) hL
    unfold taylorMajor at hg
    linarith only [hn, hg]
  have he := hasSum_le hh (hasSum_geometric_two.mul_left _) ht
  norm_num [sum_range_succ, Nat.factorial] at he
  linarith only [he, h0, mul_nonneg hr h1]

theorem radius_bound (hm : 3 ≤ m) : radius m ≤ 1/4 := by
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 9 ≤ (m : ℝ)^2 := by nlinarith
  have h₂ : (1 : ℝ) ≤ 4^(m-2) := one_le_pow₀ (by norm_num)
  have h₃ : (8 : ℝ) ≤ (m : ℝ)^2 - 1 := by linarith
  have h₄ : (4 : ℝ) ≤ 559872 * 4^(m-2) * (m : ℝ)^2 * ((m : ℝ)^2 - 1) := by
    calc
      _ ≤ (559872 : ℝ) * 1 * 9 * 8 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        h₁ (by norm_num) (by positivity)) h₃ (by norm_num) (by positivity)
  exact one_div_le_one_div_of_le (by norm_num) h₄

theorem radius_exact (hm : 3 ≤ m) :
    729 * radius m * (96 * 4^(m-2) * (m : ℝ) * ((m : ℝ)-1)) =
      1 / (8 * m * ((m : ℝ)+1)) := by
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < (m : ℝ) - 1 := by linarith
  unfold radius
  rw [show (m : ℝ)^2 - 1 = (m-1 : ℝ)*(m+1) by ring]
  field_simp
  ring

end
end RefinedBMV.Phase5R3
