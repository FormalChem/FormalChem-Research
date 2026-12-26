module

public import FormalChemResearch.PerdewSunFx.EnergyInt

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Polynomial MeasureTheory Real Set

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

noncomputable section

@[expose] def amplitude (r : Row) (n : ℕ) :=
  ((r.coefficients[n]?.getD 0:ℤ):ℝ) / 10^22

theorem expansion_eval (r : Row) (x : ℝ) :
    (expansion r).eval x = ∑ j ∈ range 128, amplitude r j * (basis j).eval x := by
  rw [expansion,eval_finsetSum,← Fin.sum_univ_eq_sum_range]
  simp only [eval_mul,eval_C,amplitude]

private def crossTerm (r : Row) (i j : ℕ) (t : ℝ) :=
  (amplitude r i * amplitude r j) * (weight t * (basis i).eval t * (basis j).eval t)

private theorem energy_split (r : Row) (t : ℝ) :
    t * orbital r t ^ 2 = ∑ i ∈ range 128, ∑ j ∈ range 128, crossTerm r i j t := by
  have he : t * orbital r t ^ 2 =
      weight t * (expansion r).eval t * (expansion r).eval t := by
    rw [orbital,weight,show -(2*t) = -t + -t by ring, exp_add]
    ring
  rw [he,expansion_eval,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by unfold crossTerm; ring

theorem energy_integral (r : Row) :
    IntegrableOn (fun t => t * orbital r t ^ 2) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t * orbital r t ^ 2) = energyInt r / (16 * 10^44 : ℝ) := by
  have hi (i j : ℕ) : IntegrableOn (crossTerm r i j) (Ioi 0) :=
    (product_integrable i j).const_mul _
  simp_rw [energy_split]
  constructor
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  unfold energyInt
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i h => ?_
  rw [integral_finsetSum _ fun j _ => hi i j,sum_eq_single_of_mem i h]
  · simp only [crossTerm,integral_const_mul,orthogonal,↓reduceIte,amplitude,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat]
    ring
  · intro j _ hj
    simp [crossTerm,integral_const_mul,orthogonal,Ne.symm hj]

end
end FormalChemResearch.PerdewSunFx.D128
