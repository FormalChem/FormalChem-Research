import BoxJetSound

namespace RefinedBMV.AllNCubic.Interior
open Finset

/-- A lower bound using a floored jet, its prefix rounding error, an upper
bound for the mass at one, and a lower bound for the retained majorant mass. -/
theorem box_remainder_from_majorant (d t : ℕ) (a m r : ℕ → ℝ) (x R U V : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hmajor : ∀ i ∈ range (d+1+t), |a i| ≤ m i)
    (htotal : ∑ i ∈ range (d+1+t), m i ≤ U)
    (hkeep : V ≤ ∑ i ∈ range (d+1), m i)
    (hround : ∑ i ∈ range (d+1), |a i-r i| ≤ R) :
    (∑ i ∈ range (d+1), r i*x^i) - (R+U-V) ≤ ∑ i ∈ range (d+1+t), a i*x^i := by
  have low : ∑ i ∈ range (d+1), (r i*x^i-a i*x^i) ≤ R := by
    apply le_trans _ hround
    apply sum_le_sum
    intro i _
    calc
      _ = (r i-a i)*x^i := by ring
      _ ≤ |r i-a i| * x^i := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx _)
      _ ≤ |a i-r i| := by
        rw [abs_sub_comm (a i) (r i)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx' (n := i)) (abs_nonneg (r i-a i))
  have high : ∑ i ∈ range t, -(m (d+1+i)) ≤ ∑ i ∈ range t, a (d+1+i)*x^(d+1+i) := by
    apply sum_le_sum
    intro i hi
    let j := d+1+i
    have hj : j ∈ range (d+1+t) := mem_range.mpr (by dsimp [j]; have := mem_range.mp hi; omega)
    calc
      -m j ≤ -|a j| := neg_le_neg (hmajor j hj)
      _ ≤ -(|a j| * x^j) := neg_le_neg <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx') (abs_nonneg (a j))
      _ ≤ a j * x^j := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hx _)
  rw [sum_sub_distrib] at low
  rw [sum_neg_distrib] at high
  rw [sum_range_add m (d+1) t] at htotal
  rw [sum_range_add (fun i => a i*x^i) (d+1) t]
  linarith

end RefinedBMV.AllNCubic.Interior
