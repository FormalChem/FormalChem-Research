module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Series

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open MvPolynomial Finset
noncomputable section

def term (b : Count) (c : ℂ) : PowerSeries Poly :=
  PowerSeries.C (monomial b c) * PowerSeries.X ^ degree b

def remaining (B : Mat 3) (a b : Count) : Poly :=
  ∏ i, linear B i ^ (a i - b i)

theorem shifted (B : Mat 3) (a b : Count) (c : ℂ) (n : ℕ) :
    (PowerSeries.coeff n (term b c * inverseSeries B)).coeff a =
    if degree a = n then (monomial b c * remaining B a b).coeff a else 0 := by
  rw [term,mul_right_comm,PowerSeries.coeff_mul_X_pow']
  by_cases h : b ≤ a
  · have hd : degree a = degree b + degree (a-b) := by
      rw [← show b + (a-b) = a from add_tsub_cancel_of_le h]
      rw [add_tsub_cancel_left]
      simp [degree,sum_add_distrib]
    rw [coeff_monomial_mul',ite_eq_left h]
    have hr : (remaining B a b).coeff (a-b) = diagonalCoeff B (a-b) := by
      rw [diagonalCoeff,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hr]
    split_ifs <;> simp only [PowerSeries.coeff_C_mul,coeff_monomial_mul',ite_eq_left h,
      inverse_coeff,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] <;>
      (try split_ifs) <;> first | rfl | exact mul_zero _ | omega
  · rw [coeff_monomial_mul',ite_eq_right h]
    split <;> simp [PowerSeries.coeff_C_mul,coeff_monomial_mul',h]

def active (B : Mat 3) (a : Count) (i : Fin 3) : Poly :=
  if a i = 0 then 1 else linear B i

def base (B : Mat 3) (a : Count) : Poly := ∏ i, linear B i ^ (a i - 1)

theorem split_factor (B : Mat 3) (a : Count) (i : Fin 3) :
    linear B i ^ a i = linear B i ^ (a i - 1) * active B a i := by
  unfold active
  cases a i <;> simp [pow_succ]

end
end FormalChemResearch.RefinedBMV.PhaseOrder
