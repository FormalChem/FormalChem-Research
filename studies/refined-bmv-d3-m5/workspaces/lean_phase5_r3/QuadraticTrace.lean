import CompositionTrace
import Quadratic
import Energy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}

theorem wordAvg_symm (n m : ℕ) (A B : (Mat d)) : wordAvg n m A B = wordAvg m n B A := by
  classical
  unfold wordAvg wordSum
  rw [Nat.add_comm m n, ← Nat.choose_symm_of_eq_add (show n + m = n + m from rfl)]
  congr 2
  apply Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
  · intro S hS
    simp_all [Finset.mem_powersetCard, Finset.card_compl]
  · intro S hS
    simp_all [Finset.mem_powersetCard, Finset.card_compl]
  · simp
  · simp
  · intro S _
    simp [wordProd, ite_not]

theorem trace_conj (U : Matrix.unitaryGroup (Fin d) ℂ) (X : (Mat d)) :
    (Unitary.conjStarAlgAut ℂ _ U X).trace = X.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem wordAvg_unitary (n m : ℕ) (A B : (Mat d)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    wordAvg n m ((U : (Mat d)) * A * star (U : (Mat d))) ((U : (Mat d)) * B * star (U : (Mat d))) =
      wordAvg n m A B := by
  let e := Unitary.conjStarAlgAut ℂ _ U
  change wordAvg n m (e A) (e B) = _
  have h (S : Finset (Fin (n + m))) : wordProd (e A) (e B) S = e (wordProd A B S) := by
    simp [wordProd, map_list_prod, List.map_map, Function.comp_def, apply_ite]
  simp only [wordAvg, wordSum, h, ← map_sum]
  rw [trace_conj]


def twoInsert (K B : Mat d) (j l : ℕ) : ℝ :=
  ((K * B^j * (K * B^l)).trace).re

theorem twoInsert_symm (K B : Mat d) (j l : ℕ) :
    twoInsert K B j l = twoInsert K B l j := by
  unfold twoInsert
  rw [Matrix.trace_mul_comm]

theorem wordAvg_two (K B : Mat d) (m : ℕ) :
    (m + 1 : ℝ) * (wordAvg 2 m K B).re =
      ∑ j ∈ range (m+1), twoInsert K B j (m-j) := by
  rw [wordAvg_symm, wordAvg_eq_compAvg _ _ (by decide)]
  rw [show m + 2 - 1 = m + 1 by omega, show 2 - 1 = 1 by decide, Nat.choose_one_right,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    Complex.re_sum]
  refine sum_nbij' (fun c => c 0) (fun j => ![j, m-j]) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_compositions, Fin.sum_univ_two] at hc
    rw [mem_range]; omega
  · intro j hj
    rw [mem_range] at hj
    simp [Fin.sum_univ_two, Nat.add_sub_of_le (show j ≤ m by omega)]
  · intro c hc
    rw [mem_compositions, Fin.sum_univ_two] at hc
    funext i
    fin_cases i <;> simp
    omega
  · intro j _; rfl
  · intro c hc
    rw [mem_compositions, Fin.sum_univ_two] at hc
    rw [show m - c 0 = c 1 by omega, ← List.ofFn_eq_map]
    simp [twoInsert, List.ofFn_succ]

theorem total_insertion_gap (K B : Mat d) (m : ℕ) :
    (m + 1 : ℝ) * (twoInsert K B 0 m - (wordAvg 2 m K B).re) =
      ∑ j ∈ Icc 1 (m-1), (twoInsert K B 0 m - twoInsert K B j (m-j)) := by
  rw [mul_sub, wordAvg_two]
  have he : (m + 1 : ℝ) * twoInsert K B 0 m = ∑ _j ∈ range (m+1), twoInsert K B 0 m :=
    by simp
  rw [he, ← sum_sub_distrib]
  symm
  apply sum_subset
  · intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]; omega
  · intro i hi hi'
    rw [mem_range] at hi
    rw [mem_Icc] at hi'
    rcases show i = 0 ∨ i = m by omega with rfl|rfl
    · simp
    · rw [Nat.sub_self, twoInsert_symm K B _ 0, sub_self]

theorem twoInsert_diag (K : Mat d) (hK : K.IsHermitian) (b : Fin d → ℝ) (j l : ℕ) :
    twoInsert K (diagonal (Complex.ofReal ∘ b)) j l =
    ∑ u, ∑ v, ‖K u v‖^2 * b v ^ j * b u ^ l := by
  rw [twoInsert, Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Matrix.diagonal_pow, Matrix.mul_diagonal, Pi.pow_apply, Function.comp_apply]
  have hp : K u v * K v u = ((‖K u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hK.apply v u, Complex.sq_norm, ← Complex.mul_conj]; rfl
  have he : K u v * (b v : ℂ)^j * (K v u * (b u : ℂ)^l) =
      ((‖K u v‖^2 * b v ^ j * b u ^ l : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hp, Complex.ofReal_pow, Complex.ofReal_pow]
    ring
  rw [he, Complex.ofReal_re]

theorem insertion_spectral (K B : Mat d) (hK : K.IsHermitian) (hB : B.IsHermitian)
    (j l : ℕ) :
    let X := Unitary.conjStarAlgAut ℂ _ (star hB.eigenvectorUnitary) K
    let b := hB.eigenvalues
    twoInsert K B j l = ∑ u, ∑ v, ‖X u v‖^2 * b v ^ j * b u ^ l := by
  let U := star hB.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have he : (e K).IsHermitian := by
    change star (e K) = e K
    rw [← map_star, show star K = K from hK.eq]
  have hd : e B = diagonal (Complex.ofReal ∘ hB.eigenvalues) :=
    hB.conjStarAlgAut_star_eigenvectorUnitary
  have ht : twoInsert K B j l = twoInsert (e K) (e B) j l := by
    unfold twoInsert
    simp only [← map_pow, ← map_mul]
    exact congrArg Complex.re (trace_conj U _).symm
  rw [ht, hd]
  exact twoInsert_diag _ he _ _ _

theorem quadratic_trace (K B : Mat d) (hK : K.IsHermitian) (hm : 3 ≤ m) (hB : shape m B) :
    energy m K B hB.1 ≤
      2 * ((m + 1 : ℝ) * (twoInsert K B 0 m - (wordAvg 2 m K B).re)) := by
  let X := Unitary.conjStarAlgAut ℂ _ (star hB.1.eigenvectorUnitary) K
  let b := hB.1.eigenvalues
  rw [total_insertion_gap, mul_sum]
  let g (u v : Fin d) (j : ℕ) :=
    ‖X u v‖^2 * ((b v ^ j - b u ^ j) * (b v ^ (m-j) - b u ^ (m-j)))
  have he (j : ℕ) (hj : j ∈ Icc 1 (m-1)) :
      2 * (twoInsert K B 0 m - twoInsert K B j (m-j)) = ∑ u, ∑ v, g u v j := by
    have hle : j ≤ m := by have := mem_Icc.mp hj; omega
    calc
      _ = twoInsert K B 0 m + twoInsert K B m 0 -
          (twoInsert K B j (m-j) + twoInsert K B (m-j) j) := by
            rw [twoInsert_symm K B m 0, twoInsert_symm K B (m-j) j]; ring
      _ = _ := by
        simp only [insertion_spectral K B hK hB.1, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        change ‖X u v‖^2 * b v ^ 0 * b u ^ m + ‖X u v‖^2 * b v ^ m * b u ^ 0 -
          (‖X u v‖^2 * b v ^ j * b u ^ (m-j) + ‖X u v‖^2 * b v ^ (m-j) * b u ^ j) = _
        unfold g
        rw [← Nat.add_sub_of_le hle, Nat.add_sub_cancel_left, pow_add, pow_add]
        ring
  rw [sum_congr rfl he, sum_comm]
  unfold energy
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  have hsign : (0 ≤ b v ∧ 0 ≤ b u) ∨ Even m :=
    hB.2.symm.imp_left fun hp => ⟨hp.eigenvalues_nonneg v, hp.eigenvalues_nonneg u⟩
  have h := Dm_lower m hm (b v) (b u) hsign
  rw [max_comm, Dm, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  unfold g
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end
end RefinedBMV.Phase5R3
