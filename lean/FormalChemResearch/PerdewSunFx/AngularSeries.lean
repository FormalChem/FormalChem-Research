module

public import FormalChemResearch.PerdewSunFx.RadialSeries

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real Polynomial
noncomputable section
set_option maxHeartbeats 2000000

@[expose] def modePoly (row : Row) (i : ℕ) (p : ℝ[X]) :=
  C ((∑ j ∈ range 128, if i ≤ j then amplitude row j * multiplier j i else 0)/4) *
    p^(i+2)

theorem modePoly_eval (row : Row) (i : ℕ) (p : ℝ[X]) (r : ℝ) :
    (modePoly row i p).eval r = mode row (p.eval r / 2) i := by
  rw [modePoly,eval_mul,eval_C,eval_pow,mode,show 2*(p.eval r/2) = p.eval r by ring,pow_add]
  ring

theorem modePoly_degree (row : Row) (i : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 1) :
    (modePoly row i p).natDegree ≤ i+2 := by
  unfold modePoly
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add,natDegree_pow]
  simpa using Nat.mul_le_mul_right (i+2) hp

@[expose] def rowPoly (row : Row) (k : ℕ) :=
  ∑ i ∈ range 128, ∑ j ∈ range 128,
    modePoly row i (1+X) * modePoly row j (1-X) * C (radialScale (i+j+3) k)

theorem rowPoly_degree (row : Row) (k : ℕ) : (rowPoly row k).natDegree ≤ 258 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,add_zero]
  refine natDegree_mul_le.trans ?_
  have h₁ : (1+X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have h₂ : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  exact (add_le_add (modePoly_degree _ _ h₁) (modePoly_degree _ _ h₂)).trans
    (by simp at hi hj; omega)

@[expose] def angularPoly (rs : List Row) (k : ℕ) :=
  (rs.map fun row => C (row.weight/(10:ℝ)^29) * rowPoly row k).sum

theorem angularPoly_degree (rs : List Row) (k : ℕ) :
    (angularPoly rs k).natDegree ≤ 258 := by
  induction rs with
  | nil => simp [angularPoly]
  | cons row rs ih =>
    rw [angularPoly,List.map_cons,List.sum_cons]
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ih)
    rw [natDegree_C,zero_add]
    exact rowPoly_degree _ _

theorem angularPoly_eval (rs : List Row) (k : ℕ) (r : ℝ) :
    (angularPoly rs k).eval r = angularScale rs r k := by
  induction rs with
  | nil => simp [angularPoly,angularScale]
  | cons row rs ih =>
    unfold angularPoly angularScale at *
    simp only [List.map_cons,List.sum_cons,eval_add,ih]
    simp only [eval_add,eval_mul,eval_C,rowPoly,
      eval_finsetSum,modePoly_eval,eval_sub,eval_one,eval_X,rowScale]

private theorem symmetrize (p : ℝ[X]) (r : ℝ) (n : ℕ) :
    (∑ i ∈ range (2*n), p.coeff i*r^i) + (∑ i ∈ range (2*n), p.coeff i*(-r)^i) =
      2 * ∑ i ∈ range n, p.coeff (2*i) * r^(2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ _ (2*n),sum_range_succ _ (2*n+1),
      sum_range_succ _ (2*n),sum_range_succ]
    rw [pow_succ (-r),show (-r)^(2*n) = r^(2*n) by rw [pow_mul,neg_sq,← pow_mul],pow_succ r]
    linarith only [ih]

theorem even_expansion (k : ℕ) (r : ℝ) :
    angularScale factors r k =
      ∑ i ∈ range 130, (angularPoly factors k).coeff (2*i) * r^(2*i) := by
  let p := angularPoly factors k
  have hd : p.natDegree < 2*130 := (angularPoly_degree _ _).trans_lt (by decide)
  have h := symmetrize p r 130
  rw [← eval_eq_sum_range' hd,← eval_eq_sum_range' hd,angularPoly_eval,
    angularPoly_eval,angularScale_neg] at h
  linarith only [h]

end
end FormalChemResearch.PerdewSunFx.D128
