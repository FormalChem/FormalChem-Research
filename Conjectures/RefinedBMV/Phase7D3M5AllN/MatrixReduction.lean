import Walk
import Comparison
import ContinuumLimit
import SpecDefeq

namespace RefinedBMV.Phase7H
open Matrix Filter Phase5R3
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

theorem triangle_bound (B : B3) (hB : B.IsHermitian) :
    tri B ^ 2 ≤ ‖B 1 2‖^2 * ‖B 0 2‖^2 * ‖B 0 1‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (B 0 1*B 1 2*B 2 0)) 2
  have h20 : ‖B 2 0‖ = ‖B 0 2‖ := by rw [← hB.apply 2 0, Complex.star_def, Complex.norm_conj]
  simpa [tri, sq_abs, norm_mul, mul_pow, h20, mul_comm, mul_left_comm, mul_assoc] using h

theorem determinant_bound (B : B3) (hB : B.PosSemidef) :
    (B 0 0).re * ‖B 1 2‖^2 + (B 1 1).re * ‖B 0 2‖^2 + (B 2 2).re * ‖B 0 1‖^2 ≤
    (B 0 0).re * (B 1 1).re * (B 2 2).re + 2*tri B := by
  have h := (Complex.nonneg_iff.mp hB.det_nonneg).1
  rw [Matrix.det_fin_three] at h
  have hdiag (i : I) : (B i i).im = 0 := Complex.conj_eq_iff_im.mp (hB.1.apply i i)
  unfold tri
  simp only [(hB.1.apply 1 0).symm, (hB.1.apply 2 0).symm, (hB.1.apply 2 1).symm,
    Complex.star_def, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hdiag] at h ⊢
  linarith only [h]

def StrictRows (n : ℕ) : Prop :=
  ∀ a : V, 0 < a 0 → a 0 < a 1 → a 1 < a 2 → Rows (slots n a)

def pathSum (n : ℕ) (a : V) (B : B3) : ℝ :=
  ∑ p : Fin 5 → I, (pathWeight B p).re * deltaKernel n 5 (a ∘ p)

theorem pathSum_of_rows {n : ℕ} {a : V} (ha : ∀ i, 0 ≤ a i) (hr : Rows (slots n a))
    (B : B3) (hB : B.PosSemidef) : 0 ≤ pathSum n a B := by
  have hdiag (i : I) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  unfold pathSum
  rw [paths_eq_quintic n a ha B hB.1]
  exact mul_nonneg (by norm_num) (orbit_of_rows (slots_nonneg n a ha) hr
    (hdiag 0) (hdiag 1) (hdiag 2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (psd_entry_norm_sq_le B hB 1 2) (psd_entry_norm_sq_le B hB 0 2)
    (psd_entry_norm_sq_le B hB 0 1) (determinant_bound B hB) (triangle_bound B hB.1))

theorem pathSum_sorted {n : ℕ} (hr : StrictRows n) {a : V} (ha : ∀ i, 0 ≤ a i)
    (h : Monotone a) (B : B3) (hB : B.PosSemidef) : 0 ≤ pathSum n a B := by
  let u (t : ℝ) (i : I) := a i + t * ((i.val : ℝ) + 1)
  have hc : Continuous (fun t => pathSum n (u t) B) := by
    unfold pathSum deltaKernel kappaKernel u
    simp only [Function.comp_apply]
    fun_prop (disch := positivity)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ pathSum n (u t) B := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hu (i) : 0 < u t i := add_pos_of_nonneg_of_pos (ha _) (by positivity)
    have h01 := h (show (0 : I) ≤ 1 by decide)
    have h12 := h (show (1 : I) ≤ 2 by decide)
    exact pathSum_of_rows (fun i => (hu i).le) (hr (u t) (hu 0)
      (by norm_num [u]; linarith) (by norm_num [u]; linarith)) B hB
  have hu : u 0 = a := by funext i; simp [u]
  simpa only [hu] using ge_of_tendsto (f := fun t => pathSum n (u t) B)
    (x := 𝓝[>] 0) hc.continuousWithinAt hp

theorem pathSum_perm (n : ℕ) (a : V) (B : B3) (e : Equiv.Perm I) :
    pathSum n (a ∘ e) (B.submatrix e e) = pathSum n a B := by
  exact (Equiv.arrowCongr (Equiv.refl (Fin 5)) e).sum_comp
    (fun p => (pathWeight B p).re * deltaKernel n 5 (a ∘ p))

theorem conjectureE_of_strictRows {n : ℕ} (hr : StrictRows n) : ConjectureE 3 n 5 := by
  apply conjectureE_of_diagonal
  intro a B ha hB
  apply sub_nonneg.mp
  rw [path_expansion_re n 5 (by decide) a ha B]
  change 0 ≤ pathSum n a B
  rw [← pathSum_perm n a B (Tuple.sort a)]
  exact pathSum_sorted hr (fun i => ha _) (Tuple.monotone_sort a) _
    (hB.submatrix (Tuple.sort a))

theorem continuum_of_finite (h : ∀ n : ℕ, 1 ≤ n → ConjectureE 3 n 5) :
    ∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B := by
  intro H B hH hB
  refine ge_of_tendsto (defect_limit 5 H B hH) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact sub_nonneg.mpr (h n hn _ B (exp_scaled_posDef H hH ((n : ℝ)⁻¹)).posSemidef hB)

def QuinticClaims : Prop :=
  (∀ n : ℕ, 1 ≤ n → RefinedBMV.ConjectureE 3 n 5) ∧
  (∀ n : ℕ, 1 ≤ n → RefinedBMV.ConjectureL 3 n 5) ∧
  (∀ m : ℕ, 1 ≤ m → RefinedBMV.ConjectureL 3 5 m) ∧
  (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B)

theorem claims_of_strictRows (h : ∀ n : ℕ, 1 ≤ n → StrictRows n) : QuinticClaims := by
  have e := fun n hn => conjectureE_of_strictRows (h n hn)
  have l := fun n hn => conjectureE_implies_conjectureL (by decide) (e n hn)
  exact ⟨e, l, fun m hm => conjectureL_symm (l m hm), continuum_of_finite e⟩

end
end RefinedBMV.Phase7H
