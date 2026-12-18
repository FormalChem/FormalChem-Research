import FrozenMirror

/-! # Spectral facts: the operator-ball characterisation and the spectral window

Ported from `phase5_design/probes_5b/Spectral.lean` to narrow imports. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3

open Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

theorem ball_iff (H : M) (h : H.IsHermitian) (c r : ℝ) (hr : 0 ≤ r) :
    ‖H - c • (1 : M)‖ ≤ r ↔ ∀ i, |h.eigenvalues i - c| ≤ r := by
  let U := star h.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hn (Y : M) : ‖e Y‖ = ‖Y‖ := by
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hd : e H = diagonal (Complex.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have hi : e (c • (1 : M)) = diagonal (fun _ : Fin d => (c : ℂ)) := by
    rw [← algebraMap_smul ℂ c (1 : M), map_smul, map_one]
    simp [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  rw [← hn, map_sub, hd, hi, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hr]
  simp [← Complex.ofReal_sub]

theorem spectral_window (H : M) (h : H.IsHermitian) (r : ℝ) (hr : 0 < r) :
    Metric.diam (spectrum ℝ H) ≤ 2*r ↔
    ∃ (K : M) (c : ℝ), K.IsHermitian ∧ ‖K‖ ≤ 1 ∧ H = c • (1 : M) + r • K := by
  rw [h.spectrum_real_eq_range_eigenvalues]
  constructor
  · intro hw
    have hx : ∃ c, ∀ i, |h.eigenvalues i - c| ≤ r := by
      cases isEmpty_or_nonempty (Fin d) with
      | inl he => exact ⟨0,fun i => isEmptyElim i⟩
      | inr he =>
        obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
        refine ⟨h.eigenvalues i + r,fun j => ?_⟩
        have hdist := (Metric.dist_le_diam_of_mem (Set.finite_range h.eigenvalues).isBounded
          (Set.mem_range_self j) (Set.mem_range_self i)).trans hw
        rw [Real.dist_eq] at hdist
        have hlow := hi j (Finset.mem_univ j)
        exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hdist).2]⟩
    obtain ⟨c,hc⟩ := hx
    have hnorm := (ball_iff H h c r hr.le).mpr hc
    refine ⟨r⁻¹ • (H - c • (1 : M)), c, ?_, ?_, ?_⟩
    · exact (h.sub ((isHermitian_one).smul (IsSelfAdjoint.all c))).smul (IsSelfAdjoint.all _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact hnorm
    · rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  · rintro ⟨K,c,_,hK,hc⟩
    have hb : ‖H - c • (1 : M)‖ ≤ r := by
      rw [hc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hK
    have hi := (ball_iff H h c r hr.le).mp hb
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hi i)).1,(abs_le.mp (hi j)).2],
      by linarith [(abs_le.mp (hi j)).1,(abs_le.mp (hi i)).2]⟩

end RefinedBMV.Phase5R3
