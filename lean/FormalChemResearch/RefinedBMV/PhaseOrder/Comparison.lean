module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Master
public import FormalChemResearch.RefinedBMV.PhaseOrder.Resolvent

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix PowerSeries
open scoped ComplexOrder MatrixOrder
noncomputable section

set_option maxHeartbeats 1200000 in
theorem determinant_pencil (B : Mat 3) : (pencil B).det = denominator B := by
  simp [pencil,walkMatrix,Matrix.det_fin_three,denominator,term,minor,degree,
    Fin.sum_univ_three,Finsupp.single_apply,MvPolynomial.monomial_add_single,
    ← MvPolynomial.C_mul_X_eq_monomial,← MvPolynomial.C_apply]
  ring

theorem trace_rule (B : Mat 3) : denominator B * traceSeries B =
    3 * denominator B - X * derivative (denominator B) := by
  rw [← determinant_pencil,resolvent_trace,pencil_trace]

theorem positive_one : Positive 1 := by
  intro n a
  rw [coeff_one]
  split <;> simp [MvPolynomial.coeff_one]
  split <;> simp

theorem Positive.euler {s : Series} (hs : Positive s) : Positive (X * derivative s) := by
  intro n a
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_derivative,← Nat.cast_succ,mul_comm,← nsmul_eq_mul,
      AddMonoidAlgebra.coeff_smul_apply]
    exact nsmul_nonneg (hs _ _) _

theorem Positive.term {b : Count} {c : ℂ} (hc : 0 ≤ c) : Positive (term b c) := by
  intro n a
  rw [PhaseOrder.term,coeff_C_mul_X_pow]
  split
  · rw [MvPolynomial.coeff_monomial]
    split <;> first | assumption | exact le_rfl
  · simp

theorem compare_trace {B D : Mat 3} (hb : B.PosSemidef) (hd : D.PosSemidef)
    (hp : Positive (denominator D - denominator B)) :
    Positive (traceSeries B - traceSeries D) := by
  let w := (denominator D - denominator B) * inverseSeries D
  let v := (denominator D - denominator B) * inverseSeries B
  have e : denominator D * (1-w) = denominator B := by
    unfold w
    linear_combination (denominator B - denominator D) * master D
  have f : 1 + v = denominator D * inverseSeries B := by
    unfold v
    linear_combination -master B
  have t := trace_rule B
  rw [← e,Derivation.leibniz,map_sub,derivative_one,smul_eq_mul,smul_eq_mul] at t
  have u : denominator B * (traceSeries B - traceSeries D) =
      denominator D * (X * derivative w) := by
    rw [← e]
    linear_combination t - (1-w) * trace_rule D
  have q : traceSeries B - traceSeries D = (1+v) * (X * derivative w) := by
    rw [f]
    linear_combination inverseSeries B * u - (traceSeries B - traceSeries D) * master B
  rw [q]
  exact (positive_one.add (hp.mul (positive_inverse hb))).mul (hp.mul (positive_inverse hd)).euler

end
end FormalChemResearch.RefinedBMV.PhaseOrder
