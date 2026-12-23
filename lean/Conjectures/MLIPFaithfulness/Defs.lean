import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.MLIPFaithfulness
noncomputable section

variable {m : ℕ}

def ErrorBox (ε : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {δ | ∀ r, |δ r| ≤ ε r}

def linearScore (a x : Fin m → ℝ) : ℝ := ∑ r, a r * x r

def score (a : Fin m → ℝ) (b : ℝ) (x : Fin m → ℝ) : ℝ :=
  linearScore a x + b

def radius (a ε : Fin m → ℝ) : ℝ := ∑ r, |a r| * ε r

/-- The minimizing corner. Zero coefficients need no perturbation. -/
def adverse (a ε : Fin m → ℝ) : Fin m → ℝ :=
  fun r => if a r < 0 then ε r else if a r = 0 then 0 else -ε r

theorem adverse_mem (a : Fin m → ℝ) {ε : Fin m → ℝ} (h : ∀ r, 0 ≤ ε r) :
    adverse a ε ∈ ErrorBox ε := by
  intro r
  unfold adverse
  split_ifs <;> simp [abs_of_nonneg (h r), h r]

theorem adverse_eq (a ε : Fin m → ℝ) : linearScore a (adverse a ε) = -radius a ε := by
  unfold linearScore radius adverse
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with h h'
  · rw [abs_of_neg h]; ring
  · simp [h']
  · rw [abs_of_nonneg (le_of_not_gt h)]; ring

theorem linear_bound (a : Fin m → ℝ) {δ ε : Fin m → ℝ} (h : δ ∈ ErrorBox ε) :
    |linearScore a δ| ≤ radius a ε := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h r) (abs_nonneg _)

end
end Conjectures.MLIPFaithfulness
