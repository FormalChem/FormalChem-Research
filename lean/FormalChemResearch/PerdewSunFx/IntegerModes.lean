module

public import FormalChemResearch.PerdewSunFx.Cosine

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Polynomial
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

/-- Remove factorials and the common amplitude denominator before taking products. -/
@[expose] def integerMode (row : Row) (i : ℕ) : ℤ :=
  ∑ j ∈ range 128, if i ≤ j then
    row.coefficients[j]?.getD 0 * ((j+3).choose (j-i):ℤ) * (-1)^i else 0

@[expose] def momentScale (i j : ℕ) :=
  (i+j).choose i * (i+j+1) * (i+j+2) * (i+j+3)

@[expose] def momentMatrix (rs : List Row) (i j : ℕ) : ℤ :=
  (rs.map fun row => (row.weight:ℤ) * integerMode row i * integerMode row j *
    momentScale i j).sum

theorem integerMode_spec (row : Row) (i : ℕ) :
    (∑ j ∈ range 128, if i ≤ j then amplitude row j * multiplier j i else 0) =
      (integerMode row i:ℝ) / (10^22 * (i.factorial:ℝ)) := by
  rw [integerMode,Int.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  split
  · simp only [amplitude,multiplier,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Int.cast_neg,Int.cast_one,div_eq_mul_inv,mul_inv]
    ring
  · simp

theorem scale_spec (i j : ℕ) :
    (momentScale i j:ℝ) * i.factorial * j.factorial = (i+j+3).factorial := by
  have he := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+j by omega)
  rw [Nat.add_sub_cancel_left] at he
  have h : momentScale i j * i.factorial * j.factorial = (i+j+3).factorial := by
    unfold momentScale
    rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,← he]
    ring
  exact_mod_cast h

@[expose] def cleared (i j k : ℕ) (z : ℤ) :=
  z * ((i+j+4).choose (k+1):ℤ) * 2^(258-(i+j+4))

@[expose] def denominator : ℕ := 16 * 10^73 * 2^258

theorem clear_mode {i j : ℕ} (hi : i < 128) (hj : j < 128) (k : ℕ) (row : Row) :
    (row.weight/(10:ℝ)^29) *
      ((integerMode row i / (10^22*(i.factorial:ℝ))/4) *
        (integerMode row j / (10^22*(j.factorial:ℝ))/4) * radialScale (i+j+3) k) =
    (cleared i j k ((row.weight:ℤ)*integerMode row i*integerMode row j*momentScale i j) : ℝ) /
      denominator := by
  have h₁ : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₃ : (2:ℝ)^258 = 2^(258-(i+j+4))*2^(i+j+4) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  unfold cleared denominator radialScale
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  rw [← scale_spec i j,h₃]
  field_simp
  ring

noncomputable section

@[expose] def tensor (i j : ℕ) : ℝ[X] :=
  (1+X)^(i+2) * (1-X)^(j+2)

theorem reweight {i j : ℕ} (hi : i < 128) (hj : j < 128) (k : ℕ) (row : Row) :
    C (row.weight/(10:ℝ)^29) *
      (modePoly row i (1+X) * modePoly row j (1-X) * C (radialScale (i+j+3) k)) =
    C ((cleared i j k ((row.weight:ℤ)*integerMode row i*integerMode row j*momentScale i j) : ℝ) /
      denominator) * tensor i j := by
  rw [← clear_mode hi hj k row,modePoly,modePoly,integerMode_spec,integerMode_spec,tensor]
  simp only [map_mul]
  ring

theorem integer_expansion (rs : List Row) (k : ℕ) :
    angularPoly rs k = ∑ i ∈ range 128, ∑ j ∈ range 128,
      C ((cleared i j k (momentMatrix rs i j):ℝ) / denominator) * tensor i j := by
  induction rs with
  | nil => simp [angularPoly,cleared,momentMatrix]
  | cons row rs ih =>
    rw [angularPoly,List.map_cons,List.sum_cons]
    change C _ * rowPoly row k + angularPoly rs k = _
    rw [rowPoly,mul_sum,ih,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [reweight (mem_range.mp hi) (mem_range.mp hj)]
    simp only [momentMatrix,List.map_cons,List.sum_cons,cleared,add_mul,Int.cast_add,
      add_div,map_add]

end
end FormalChemResearch.PerdewSunFx.D128
