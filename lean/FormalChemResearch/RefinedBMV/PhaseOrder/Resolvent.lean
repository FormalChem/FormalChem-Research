module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Series

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix PowerSeries
noncomputable section

abbrev Series := PowerSeries Poly

def pencil (B : Mat 3) : Matrix (Fin 3) (Fin 3) Series :=
  1 - of fun i j => X * C (walkMatrix B i j)

def resolvent (B : Mat 3) : Matrix (Fin 3) (Fin 3) Series :=
  of fun i j => mk fun n => (walkMatrix B ^ n) i j

theorem resolvent_identity (B : Mat 3) : pencil B * resolvent B = 1 := by
  rw [pencil,sub_mul,one_mul]
  ext i j n : 3
  rw [Matrix.sub_apply,Matrix.mul_apply,map_sub,map_sum]
  simp only [of_apply,mul_assoc]
  cases n with
  | zero =>
    simp [resolvent,Matrix.one_apply]
  | succ n =>
    simp only [coeff_succ_X_mul,coeff_C_mul,resolvent,of_apply,coeff_mk,pow_succ',
      Matrix.mul_apply,sub_self]
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]

def traceSeries (B : Mat 3) := (resolvent B).trace

theorem trace_coeff_series (B : Mat 3) (m : ℕ) :
    coeff m (traceSeries B) = tracePoly B m := by
  simp [traceSeries,resolvent,tracePoly,Matrix.trace]

theorem resolvent_trace (B : Mat 3) :
    (pencil B).det * traceSeries B = (pencil B).adjugate.trace := by
  have h := congrArg (fun M => (pencil B).adjugate * M) (resolvent_identity B)
  rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,one_mul,mul_one] at h
  rw [← h,Matrix.trace_smul,smul_eq_mul,traceSeries]

theorem pencil_trace (B : Mat 3) :
    (pencil B).adjugate.trace = 3 * (pencil B).det - X * derivative (pencil B).det := by
  simp [Matrix.adjugate_fin_three,Matrix.det_fin_three,Matrix.trace,Fin.sum_univ_three,
    pencil,Derivation.leibniz]
  ring

end
end FormalChemResearch.RefinedBMV.PhaseOrder
