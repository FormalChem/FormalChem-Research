import Conjectures.RefinedBMV.Phase6R1N1.Foundation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Normed.Ring.InfiniteSum

-- Adapted from RefinedBMV/lean_phase5_r3/WordSeries.lean.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase6R1N1
open Matrix NormedSpace Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}

theorem entry_le_opNorm (A : Mat d) (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  let x := EuclideanSpace.single j (1 : ℂ)
  have h := A.l2_opNorm_mulVec x
  have hi := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin d) ℂ).symm (A *ᵥ x)) i).trans h
  simpa [x, EuclideanSpace.single, PiLp.single_apply, Matrix.mulVec, dotProduct] using hi

theorem trace_le_dim (A : Mat d) : ‖A.trace‖ ≤ (d : ℝ) * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => entry_le_opNorm A i i)

theorem norm_one_matrix_le (d : ℕ) : ‖(1 : Mat d)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => le_of_eq (norm_one)

theorem matrix_prod_le (l : List (Mat d)) : ‖l.prod‖ ≤ (l.map norm).prod := by
  cases l with
  | nil => exact norm_one_matrix_le d
  | cons a t => exact List.norm_prod_le' (List.cons_ne_nil _ _)

theorem norm_wordProd (A B : Mat d) {p : ℕ} (S : Finset (Fin p)) :
    ‖wordProd A B S‖ ≤ ‖B‖ ^ S.card * ‖A‖ ^ (p - S.card) := by
  let f := S.piecewise (fun _ => B) (fun _ => A)
  have h : wordProd A B S = (List.ofFn f).prod := by
    rw [List.ofFn_eq_map]; rfl
  rw [h]
  refine (matrix_prod_le _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn]
  have he : norm ∘ f = S.piecewise (fun _ => ‖B‖) (fun _ => ‖A‖) := by
    ext i
    simp [f, Finset.piecewise, apply_ite norm]
  rw [he, Finset.prod_piecewise]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]

theorem norm_wordAvg (k m : ℕ) (A B : Mat d) :
    ‖wordAvg k m A B‖ ≤ d * ‖B‖ ^ m * ‖A‖ ^ k := by
  have hn : 0 < ((k+m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [wordAvg, wordSum, Matrix.trace_sum, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((univ : Finset (Fin (k+m))).powersetCard m).card = (k+m).choose m :=
    by simp [card_powersetCard]
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro S hS
  have hs := norm_wordProd A B S
  rw [(mem_powersetCard.mp hS).2, Nat.add_sub_cancel] at hs
  rw [mul_assoc]
  exact (trace_le_dim _).trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

theorem wordProd_scale {p : ℕ} (S : Finset (Fin p)) (A B : Mat d) (s t : ℝ) :
    wordProd (s • A) (t • B) S =
      (t ^ S.card * s ^ (p-S.card)) • wordProd A B S := by
  let f := S.piecewise (fun _ => B) (fun _ => A)
  let c := S.piecewise (fun _ => t) (fun _ => s)
  have h := (MultilinearMap.mkPiAlgebraFin ℝ p (Mat d)).map_smul_univ c f
  rw [MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_eq_map, List.ofFn_eq_map] at h
  have hc : ∏ i, c i = t ^ S.card * s ^ (p - S.card) := by
    unfold c
    rw [Finset.prod_piecewise]
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp only [RingHom.id_apply, hc] at h
  have he : (fun i => c i • f i) = (fun i => if i ∈ S then t • B else s • A) := by
    funext i
    by_cases hi : i ∈ S <;> simp [f, c, hi]
  rw [he] at h
  exact h

theorem wordAvg_scale (k m : ℕ) (A B : Mat d) (s t : ℝ) :
    wordAvg k m (s • A) (t • B) = (t ^ m * s ^ k) • wordAvg k m A B := by
  have hs : wordSum k m (s • A) (t • B) = (t ^ m * s ^ k) • wordSum k m A B := by
    rw [wordSum, wordSum, Finset.smul_sum]
    apply sum_congr rfl
    intro S hS
    rw [wordProd_scale, (mem_powersetCard.mp hS).2, Nat.add_sub_cancel]
  rw [wordAvg, hs, Matrix.trace_smul, wordAvg, mul_smul_comm]

theorem word_pow (p : ℕ) (A B : Mat d) :
    (A+B)^p = ∑ ij ∈ antidiagonal p, wordSum ij.1 ij.2 A B := by
  have h := (MultilinearMap.mkPiAlgebraFin ℝ p (Mat d)).map_add_univ (fun _ => B) (fun _ => A)
  rw [← Finset.powerset_univ, Finset.sum_powerset, card_univ, Fintype.card_fin] at h
  change (MultilinearMap.mkPiAlgebraFin ℝ p (Mat d) fun _ => B + A) = _ at h
  rw [MultilinearMap.mkPiAlgebraFin_apply_const, add_comm] at h
  rw [h, ← Finset.Nat.sum_antidiagonal_swap (f := fun ij => wordSum ij.1 ij.2 A B),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  generalize hu : p - i = u
  have he : p = u+i := by omega
  subst p
  simp only [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map, wordSum, wordProd]
  rfl

end
end RefinedBMV.Phase6R1N1
