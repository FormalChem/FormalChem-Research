module

public import FormalChemResearch.LJ8GlobalMin.Graph

/-!
# Explicit rational witnesses and the reflection symmetry

The rational witness `csConfig` is the rounded centre of the `C_s`-symmetric
capped pentagonal bipyramid, and `d2dConfig` is a rational `D_{2d}` competitor
used to separate the upper-bound margins.  Both upper bounds are checked by
exact rational arithmetic.  The witness `csConfig` has an exact mirror
reflection in the plane `z = 0`, exchanging `(4 5) (6 7)`, which is verified as
a Euclidean isometry on the rational coordinates.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- Rational witness for the `C_s` capped pentagonal bipyramid. -/
def csConfig : Config 3 8 :=
  let points : Config 3 8 :=
    ![![0, 0, 0],
      ![2607230, 0, 0],
      ![1863017, 1081881, 0],
      ![1303500, -146012, 0],
      ![754864, 853150, -663039],
      ![754864, 853150, 663039],
      ![1894460, 320940, -1071958],
      ![1894460, 320940, 1071958]]
  fun i a => points i a / 1322949

/-- Rational witness for a `D_{2d}` competitor. -/
def d2dConfig : Config 3 8 :=
  let points : Config 3 8 :=
    ![![0, 0, 0],
      ![243728, 0, 0],
      ![41267, 135694, 0],
      ![69069, 53117, 110657],
      ![121453, 37186, -60854],
      ![122275, -57154, 42655],
      ![174659, 115095, 42655],
      ![202461, 12550, 135113]]
  fun i a => points i a / 141931

private theorem witness_pairs_positive (X : Config 3 8)
    (h : ∀ i j, i < j → 0 < sqDist X i j) : CollisionFree X := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · rw [sqDist_comm X i j]
    exact h j i hgt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj8_Cs_witness_upper_bound :
    CollisionFree csConfig ∧ energy 8 csConfig < U8 := by
  constructor
  · apply witness_pairs_positive
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, dotProduct, csConfig, Fin.sum_univ_three]
  · rw [energy_eq_sum_unordered]
    simp only [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair_eq, sqDist, dotProduct, csConfig, Fin.sum_univ_three, U8]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lj8_D2d_witness_upper_bound :
    CollisionFree d2dConfig ∧ energy 8 d2dConfig < -(1976529785 : ℝ) / 100000000 := by
  constructor
  · apply witness_pairs_positive
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      norm_num [sqDist, dotProduct, d2dConfig, Fin.sum_univ_three]
  · rw [energy_eq_sum_unordered]
    simp only [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [ljPair_eq, sqDist, dotProduct, d2dConfig, Fin.sum_univ_three]

/-- Reflection permutation in the plane `z = 0`: `(4 5)(6 7)`. -/
def csReflect : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 3, 5, 4, 7, 6]
  invFun := ![0, 1, 2, 3, 5, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The orthogonal matrix of the reflection `z ↦ -z`. -/
def QRefl : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

theorem QRefl_mem : QRefl ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QRefl, Matrix.mul_apply, Fin.sum_univ_three]

/-- The rational witness is exactly invariant under the reflection `z ↦ -z`. -/
theorem csConfig_reflection :
    permute csConfig csReflect = rigid csConfig QRefl 0 := by
  funext i a
  fin_cases i <;> fin_cases a <;>
    simp [permute, rigid, csConfig, csReflect, QRefl, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Reflection invariance of the energy for the witness. -/
theorem csConfig_reflection_energy :
    energy 8 (permute csConfig csReflect) = energy 8 csConfig :=
  energy_permute csConfig csReflect

end FormalChemResearch.LJ8GlobalMin
