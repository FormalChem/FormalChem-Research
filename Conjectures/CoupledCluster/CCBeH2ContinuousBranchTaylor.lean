import Conjectures.CoupledCluster.CCBeH2ContinuousBranchSound

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace W4_CoupledCluster.CCBeH2ContinuousBranch

open CCIntervalNorm CCBeH2N2TensorCert

noncomputable section

theorem slots2_inj : Function.Injective slots2 := by
  exact fun i j => (show ∀ i j, slots2 i = slots2 j → i = j by decide +kernel) i j

theorem slots3_inj : Function.Injective slots3 := by
  exact fun i j => (show ∀ i j, slots3 i = slots3 j → i = j by decide +kernel) i j

theorem slots4_inj : Function.Injective slots4 := by
  exact fun i j => (show ∀ i j, slots4 i = slots4 j → i = j by decide +kernel) i j

variable (v : Fin 27 → ℝ) (a t : E 6)

private theorem eval_add (p q : Term) : (p+q).eval v a = p.eval v a + q.eval v a := rfl
private theorem eval_sub (p q : Term) : (p-q).eval v a = p.eval v a - q.eval v a := by
  rw [sub_eq_add_neg (Term.eval ..)]
  rfl
private theorem eval_neg (p : Term) : (-p).eval v a = -p.eval v a := rfl
private theorem eval_mul (p q : Term) : (p*q).eval v a = p.eval v a * q.eval v a := rfl
private theorem eval_zero : (0 : Term).eval v a = 0 := rfl

private theorem linear (i : Fin 6) :
    matCLM (block v a linearCols) t i =
      ∑ j, (jet i (linearCols j)).eval v a * t j := rfl

/-- The columns contain derivatives before division by the factorials. -/
theorem expansion :
    residual v a + matCLM (block v a linearCols) t +
      ((2:ℝ)⁻¹ • realize slots2 (block v a cols2) (fun _ => t) +
       (6:ℝ)⁻¹ • realize slots3 (block v a cols3) (fun _ => t) +
       (24:ℝ)⁻¹ • realize slots4 (block v a cols4) (fun _ => t)) =
    residual v (a+t) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, linear, contraction slots2_inj,
    contraction slots3_inj, contraction slots4_inj, residual, column, WithLp.ofLp_toLp, block]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.prod_empty]
  fin_cases j <;>
    simp [linearCols, cols2, cols3, cols4, slots2, slots3, slots4, jet, eval_add, eval_sub,
      eval_neg, eval_mul, eval_zero, Term.eval] <;> ring

end
end W4_CoupledCluster.CCBeH2ContinuousBranch
