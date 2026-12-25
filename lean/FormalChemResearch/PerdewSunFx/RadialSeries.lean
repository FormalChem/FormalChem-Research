module

public import FormalChemResearch.PerdewSunFx.Harmonics

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real
noncomputable section
set_option maxHeartbeats 1500000

@[expose] def radialScale (n k : ℕ) :=
  (n.factorial:ℝ) / 2^(n+1) * (n+1).choose (k+1)

theorem padded_sine (n : ℕ) (hn : n ≤ 257) (w : ℝ) :
    sineCoefficient n w = ∑ k ∈ range 258, radialScale n k * harmonic (k+1) w := by
  rw [sine_expansion,sum_range_succ']
  simp only [harmonic,Nat.cast_zero,zero_mul,sin_zero,mul_zero,add_zero]
  rw [mul_sum]
  refine (sum_congr (s₂ := range (n+1)) rfl ?_).trans
    (sum_subset (range_mono (show n+1 ≤ 258 by omega)) ?_)
  · intro k _
    rw [radialScale,mul_assoc]
  · intro k _ hk
    rw [radialScale,Nat.choose_eq_zero_of_lt (by simp at hk; omega),Nat.cast_zero,mul_zero,zero_mul]

@[expose] def rowScale (row : Row) (r : ℝ) (k : ℕ) :=
  ∑ i ∈ range 128, ∑ j ∈ range 128, mode row ((1+r)/2) i * mode row ((1-r)/2) j *
    radialScale (i+j+3) k

theorem rowScale_neg (row : Row) (r : ℝ) (k : ℕ) :
    rowScale row (-r) k = rowScale row r k := by
  unfold rowScale
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm j i,mul_comm (mode _ _ j)]

theorem pair_modes (row : Row) (r w : ℝ) :
    pairSeries row ((1+r)/2) ((1-r)/2) w =
      ∑ k ∈ range 258, rowScale row r k * harmonic (k+1) w := by
  unfold pairSeries rowScale
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [padded_sine _ (by simp at hi hj; omega),mul_sum]
  exact sum_congr rfl fun k _ => by ring

@[expose] def angularScale (rs : List Row) (r : ℝ) (k : ℕ) :=
  (rs.map fun row => (row.weight/(10:ℝ)^29)*rowScale row r k).sum

theorem angularScale_neg (rs : List Row) (r : ℝ) (k : ℕ) :
    angularScale rs (-r) k = angularScale rs r k := by
  simp only [angularScale,rowScale_neg]

theorem radial_expansion (r w : ℝ) :
    seriesValue r w = ∑ k ∈ range 258, angularScale factors r k * harmonic (k+1) w := by
  unfold seriesValue angularScale
  generalize factors = rows
  induction rows with
  | nil => simp
  | cons row rs ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih]
    rw [pair_modes,mul_sum,add_left_inj]
    exact sum_congr rfl fun k _ => by ring

end
end FormalChemResearch.PerdewSunFx.D128
