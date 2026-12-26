module

public import FormalChemResearch.MullerQ2Atomic.Endpoints

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

private def majorant (n : ℕ) : ℝ :=
  540 / (3*(2-1/101)^2*((n:ℝ)+100)^3)

private theorem reciprocal_step (x : ℝ) (h : 0 < x) :
    (3:ℝ)/(x+1)^4 ≤ 1/x^3 - 1/(x+1)^3 := by
  field_simp
  nlinarith [sq_nonneg x]

theorem angular_tail_sum (c : ℕ → ℝ) (hn : ∀ i, 0 ≤ c i)
    (hd : ∀ i, c i ≤ 540/((2-1/101)^2*((i:ℝ)+101)^4)) :
    ∑' i, c i ≤ 10201/224450000 := by
  have step (i : ℕ) : c i ≤ majorant i - majorant (i+1) := by
    apply (hd i).trans
    have t := mul_le_mul_of_nonneg_left (reciprocal_step ((i:ℝ)+100) (by positivity))
      (show (0:ℝ) ≤ 540/(3*(2-1/101)^2) by norm_num)
    unfold majorant
    push_cast
    convert t using 1 <;> simp only [div_mul_eq_div_div] <;> ring
  apply Real.tsum_le_of_sum_range_le hn
  intro n
  have b := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)
  rw [Finset.sum_range_sub' majorant] at b
  have p : 0 ≤ majorant n := by unfold majorant; positivity
  have v : majorant 0 = 10201/224450000 := by norm_num [majorant]
  linarith

end FormalChemResearch.MullerQ2Atomic
