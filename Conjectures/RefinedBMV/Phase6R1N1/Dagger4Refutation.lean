import Conjectures.RefinedBMV.Phase6R1N1.Foundation
import Conjectures.RefinedBMV.Phase6R1N1.GaussianWitness
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace RefinedBMV.Phase6R1N1
open Matrix NormedSpace
open scoped ComplexOrder

noncomputable section
namespace Witness

def A : Mat 5 := diagonal (Complex.ofReal ∘ ![1 / 20, 1, 1, 1, 20])

def B : Mat 5 := G.map GaussianInt.toComplex

def H : Mat 5 := diagonal (Complex.ofReal ∘
  ![-Real.log (20 ^ 4), 0, 0, 0, Real.log (20 ^ 4)])

private theorem positive : A.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem hermitian : B.IsHermitian := by
  have h : ∀ i j, star (G j i) = G i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  apply IsHermitian.ext
  intro i j
  exact (GaussianInt.toComplex_star (G j i)).symm.trans (congrArg GaussianInt.toComplex (h i j))

private theorem hermitianH : H.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [H]
  simp [H, h, Ne.symm h]

private theorem scaled : A = (1 / 20 : ℝ) • D.map GaussianInt.toComplex := by
  rw [D, diagonal_map (map_zero _), ← diagonal_smul]
  apply congrArg diagonal
  funext i
  fin_cases i <;> norm_num [Complex.real_smul, map_ofNat]

private theorem real_trace (X : Matrix (Fin 5) (Fin 5) GaussianInt) :
    (X.map GaussianInt.toComplex).trace.re = (X.trace.re : ℝ) := by
  rw [← AddMonoidHom.map_trace]
  exact (GaussianInt.intCast_re X.trace).symm

private theorem strict :
    (A ^ 2 * B * A ^ 2 * B * B ^ 2).trace.re < ((A * B) ^ 4).trace.re := by
  rw [scaled, B]
  simp only [smul_pow, smul_mul_assoc, mul_smul_comm, trace_smul,
    Complex.smul_re, smul_eq_mul]
  simp only [← Matrix.map_pow, ← Matrix.map_mul, real_trace, corner, center]
  norm_num

private theorem quarter : exp ((1 / 4 : ℝ) • H) = A := by
  rw [H, ← diagonal_smul, Matrix.exp_diagonal, A]
  apply congrArg diagonal
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, Function.comp_apply,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Function.comp_apply]
  apply congrArg Complex.ofReal
  fin_cases i <;> simp [mul_neg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 20), one_div]

private theorem half : exp ((1 / 2 : ℝ) • H) = A ^ 2 := by
  rw [← quarter, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

end Witness
open Witness

theorem dagger4_discrete_false :
    A.PosDef ∧ B.IsHermitian ∧ (∑ j : Fin 4, ![2, 2, 0, 0] j : ℕ) = 4 ∧
      (A ^ 2 * B * A ^ 2 * B * B ^ 2).trace.re < ((A * B) ^ 4).trace.re := by
  exact ⟨positive, hermitian, by decide, strict⟩

theorem dagger4_continuous_false :
    H.IsHermitian ∧ B.IsHermitian ∧
      (∀ j : Fin 4, (0 : ℝ) ≤ ![1/2, 1/2, 0, 0] j) ∧
      (∑ j : Fin 4, ![1/2, 1/2, 0, 0] j : ℝ) = 1 ∧
      (exp ((1/2 : ℝ) • H) * B * exp ((1/2 : ℝ) • H) * B * B ^ 2).trace.re <
        ((exp ((1/4 : ℝ) • H) * B) ^ 4).trace.re := by
  refine ⟨hermitianH, hermitian, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · rw [half, quarter]
    exact strict

theorem not_discrete_minimum :
    ¬ ∀ c : Fin 4 → ℕ, (∑ j, c j) = 4 →
      ((A * B) ^ 4).trace.re ≤ (List.ofFn fun j => A ^ c j * B).prod.trace.re := by
  intro h
  obtain ⟨_, _, hc, hlt⟩ := dagger4_discrete_false
  apply hlt.not_ge
  simpa [List.ofFn_succ, sq, mul_assoc] using h ![2, 2, 0, 0] hc

theorem not_continuous_minimum :
    ¬ ∀ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) → (∑ j, c j) = 1 →
      ((exp ((1/4 : ℝ) • H) * B) ^ 4).trace.re ≤
        (List.ofFn fun j => exp (c j • H) * B).prod.trace.re := by
  intro h
  obtain ⟨_, _, hc, hs, hlt⟩ := dagger4_continuous_false
  apply hlt.not_ge
  simpa [List.ofFn_succ, sq, mul_assoc] using h ![1/2, 1/2, 0, 0] hc hs

end
end RefinedBMV.Phase6R1N1
