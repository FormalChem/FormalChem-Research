module

public import FormalChemResearch.RefinedBMV.GaussianWitness
public import FormalChemResearch.RefinedBMV.Words

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix NormedSpace
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace Witness

def A : Mat 5 := (1/20 : ℝ) • D.map GaussianInt.toComplex
def B : Mat 5 := G.map GaussianInt.toComplex
def H : Mat 5 := diagonal fun i =>
  ((![ -Real.log (20^4), 0, 0, 0, Real.log (20^4)] i : ℝ) : ℂ)

private theorem diagonal_A : A = diagonal ![1/20, 1, 1, 1, 20] := by
  rw [A,D,diagonal_map (map_zero _),← diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> norm_num [Complex.real_smul,map_ofNat]

private theorem hermitian_B : B.IsHermitian := by
  have symm : Gᴴ = G := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine IsHermitian.ext fun i j => ?_
  exact (GaussianInt.toComplex_star (G j i)).symm.trans
    (congrArg GaussianInt.toComplex (congrFun (congrFun symm i) j))

private theorem trace_lift (X : GaussianMatrix) :
    (X.map GaussianInt.toComplex).trace.re = (X.trace.re : ℝ) := by
  rw [← AddMonoidHom.map_trace]
  exact (GaussianInt.intCast_re X.trace).symm

theorem strict_trace :
    (A^2 * B * A^2 * B * B^2).trace.re < ((A * B)^4).trace.re := by
  simp only [A,B,smul_pow,smul_mul_assoc,mul_smul_comm,trace_smul,Complex.smul_re,
    smul_eq_mul,← Matrix.map_pow,← Matrix.map_mul,trace_lift,corner,center]
  norm_num

theorem quarter_step : exp ((1/4 : ℝ) • H) = A := by
  rw [H,← diagonal_smul,Matrix.exp_diagonal,diagonal_A]
  congr 1
  funext i
  rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,Pi.smul_apply,Complex.real_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_exp]
  fin_cases i <;> simp [Real.log_pow, Real.exp_neg, Real.exp_log, one_div]

end Witness
open Witness

theorem dagger4_discrete_false :
    A.PosDef ∧ B.IsHermitian ∧ (∑ j : Fin 4, ![2,2,0,0] j : ℕ) = 4 ∧
    (A^2 * B * A^2 * B * B^2).trace.re < ((A * B)^4).trace.re := by
  refine ⟨?_,hermitian_B,by decide,strict_trace⟩
  rw [diagonal_A]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem dagger4_continuous_false :
    H.IsHermitian ∧ B.IsHermitian ∧
    (∀ j : Fin 4, (0 : ℝ) ≤ ![1/2,1/2,0,0] j) ∧
    (∑ j : Fin 4, ![1/2,1/2,0,0] j : ℝ) = 1 ∧
    (exp ((1/2 : ℝ) • H) * B * exp ((1/2 : ℝ) • H) * B * B^2).trace.re <
      ((exp ((1/4 : ℝ) • H) * B)^4).trace.re := by
  refine ⟨?_,hermitian_B,?_,?_,?_⟩
  · apply isHermitian_diagonal_of_self_adjoint
    ext i
    simp
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · have half : exp ((1/2 : ℝ) • H) = A^2 := by
      rw [← quarter_step,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      norm_num
    rw [quarter_step,half]
    exact strict_trace

/-- A Hermitian second factor need not minimize the trace at the uniform composition. -/
theorem not_discrete_minimum :
    ¬ ∀ c : Fin 4 → ℕ, (∑ j, c j) = 4 →
      ((A * B)^4).trace.re ≤ (List.ofFn fun j => A ^ c j * B).prod.trace.re := by
  obtain ⟨_,_,hs,lt⟩ := dagger4_discrete_false
  intro h
  exact lt.not_ge (by simpa [List.ofFn_succ,sq,mul_assoc] using h ![2,2,0,0] hs)

theorem not_continuous_minimum :
    ¬ ∀ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) → (∑ j, c j) = 1 →
      ((exp ((1/4 : ℝ) • H) * B)^4).trace.re ≤
        (List.ofFn fun j => exp (c j • H) * B).prod.trace.re := by
  obtain ⟨_,_,hn,hs,lt⟩ := dagger4_continuous_false
  intro h
  exact lt.not_ge (by simpa [List.ofFn_succ,sq,mul_assoc] using h ![1/2,1/2,0,0] hn hs)

end
end FormalChemResearch.RefinedBMV
