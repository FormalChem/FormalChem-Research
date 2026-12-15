import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.KernelLimit
import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.LeadingLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {d m : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

private theorem delta_scale (n : ℕ) (hm : 1 ≤ m) {x : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    deltaKernel n m (fun i => s * x i) = s ^ n * deltaKernel n m x := by
  have hmono (c : Fin m → ℕ) (hc : c ∈ compositions n m) :
      (∏ j, (s * x j) ^ c j) = s ^ n * ∏ j, x j ^ c j := by
    simp [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mem_compositions.mp hc]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold deltaKernel kappaKernel
  rw [sum_congr rfl hmono, ← mul_sum, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, Real.mul_rpow (pow_nonneg hs _) (prod_nonneg (fun j _ => hx j)),
    ← Real.rpow_natCast_mul hs, show (m : ℝ) * (n / (m : ℝ)) = n by field_simp, Real.rpow_natCast]
  ring

open scoped Classical in
private theorem group_layers (a : Fin d → ℝ) {M : ℝ} (hM : 0 < M) (B : Mat) (m : ℕ) :
    (∑ p : Fin m → Fin d, (pathWeight B p).re *
      ∑ i, if singleLow (fun l => a (p l) / M) i then (1 - a (p i) / M)⁻¹ else 0) =
    ∑ j with a j < M, M / (M - a j) * layerSum a M B m j := by
  classical
  simp only [layerSum, mul_sum]
  rw [sum_comm, sum_comm (s := univ.filter (fun j => a j < M))]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs =>
    arg 2; ext j
    rw [sum_filter]
  rw [sum_comm (s := univ.filter (fun j => a j < M))]
  refine sum_congr rfl fun p _ => ?_
  by_cases hi : a (p i) < M
  · rw [sum_eq_single_of_mem (p i) (mem_filter.mpr ⟨mem_univ _, hi⟩)]
    · have he : 1 - a (p i) / M = (M - a (p i)) / M := by field_simp
      simp [singleLow, div_lt_one hM, div_eq_one_iff_eq hM.ne', he, inv_div, hi, mul_comm]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [sum_eq_zero]
    · simp [singleLow, div_lt_one hM, hi]
    · intro j hj
      have hn : p i ≠ j := fun h => hi (h.symm ▸ (mem_filter.mp hj).2)
      simp [hn]

private theorem path_limit {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    {M : ℝ} (hM : 0 < M) (hmax : ∀ i, a i ≤ M) (B : Mat) (k : ℕ) :
    Tendsto (fun n => countComp (k+1) n *
      defect n (k+2) (diagonal (Complex.ofReal ∘ a)) B / (scale k n * M^n))
      atTop (𝓝 (∑ j with a j < M, M / (M - a j) * layerSum a M B (k+2) j)) := by
  let x (p : Fin (k+2) → Fin d) (l : Fin (k+2)) := a (p l) / M
  have hx (p : Fin (k+2) → Fin d) (l : Fin (k+2)) : x p l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ha _) hM.le, (div_le_one hM).mpr (hmax _)⟩
  rw [← group_layers _ hM]
  have h := tendsto_finsetSum univ (fun p _ =>
    (kernel_limit (hx p)).const_mul (pathWeight B p).re)
  apply h.congr'
  filter_upwards with n
  rw [defect, path_expansion_re n _ (by omega) a ha, mul_sum, sum_div]
  refine sum_congr rfl fun p _ => ?_
  have he : deltaKernel n (k+2) (a ∘ p) = M^n * deltaKernel n (k+2) (x p) := by
    rw [← delta_scale n (by omega) (fun i => (hx p i).1) hM.le]
    congr 1
    funext i
    dsimp [x]
    field_simp
  rw [he]
  field_simp

/-- Normalized large-n defect. The limit itself does not need a sign hypothesis on B. -/
theorem defect_asymptotic_limit {A : Mat} (hA : A.PosSemidef) (B : Mat)
    {M : ℝ} (hM : 0 < M) (hmax : IsGreatest (Set.range hA.1.eigenvalues) M) (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => ((n + m - 1).choose (m-1) : ℝ) *
      ((wordAvg n m A B).re - (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re) /
      ((m * (n : ℝ)^(m-2) / (m-2).factorial) * M^n)) atTop (𝓝 (leading hA M B m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 2 k] at *
  have h := (path_limit hA.eigenvalues_nonneg hM (fun i => hmax.2 ⟨i, rfl⟩)
    (inBasis hA B) k).div_const ((k+2 : ℕ) : ℝ)
  have hs : (∑ j with hA.1.eigenvalues j < M, M / (M - hA.1.eigenvalues j) *
      layerSum hA.1.eigenvalues M (inBasis hA B) (k+2) j) =
      ((k+2 : ℕ) : ℝ) * leading hA M B (k+2) := by
    rw [leading, mul_sum]
    exact sum_congr rfl fun j _ => by rw [leading_layer_identity hA M B hm]; ring
  rw [hs, mul_div_cancel_left₀ _ (by positivity)] at h
  apply h.congr'
  filter_upwards with n
  rw [← basis_defect, defect, countComp, scale, Nat.add_sub_cancel,
    show n + (k+2) - 1 = n + (k+1) by omega, show k + 2 - 1 = k+1 by omega]
  ring

theorem conjectureE_eventually_of_leading_pos {A B : Mat} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 < M) (hmax : IsGreatest (Set.range hA.1.eigenvalues) M)
    (hm : 2 ≤ m) (hL : 0 < leading hA M B m) :
    ∃ N : ℕ, ∀ n ≥ N,
      (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re < (wordAvg n m A B).re := by
  apply eventually_atTop.mp
  filter_upwards [(defect_asymptotic_limit hA B hM hmax hm).eventually
    (lt_mem_nhds hL)] with n hn
  apply lt_of_not_ge
  intro h
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h))
    (by positivity))) hn

end
end RefinedBMV.Phase7
