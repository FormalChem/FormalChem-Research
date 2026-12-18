import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.PhaseBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {B C : Three}

/-- A representative with the first two edges nonnegative real. -/
def representative (B : Three) (z : ℂ) : Three :=
  !![(B 0 0).re, ‖B 0 1‖, star z;
     ‖B 0 1‖, (B 1 1).re, ‖B 1 2‖;
     z, ‖B 1 2‖, (B 2 2).re]

theorem representative_herm (B : Three) (z : ℂ) : (representative B z).IsHermitian := by
  unfold IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [representative]

theorem representative_triple (B : Three) (z : ℂ) :
    reTriple (representative B z) = ‖B 0 1‖ * ‖B 1 2‖ * z.re := by
  simp [reTriple, representative]

theorem representative_data (hB : B.IsHermitian) {z : ℂ} (hz : ‖z‖ = ‖B 0 2‖) :
    sameData B (representative B z) := by
  have hd (i : Fin 3) : |(B i i).re| = ‖B i i‖ := by
    calc
      _ = ‖((B i i).re : ℂ)‖ := by simp
      _ = _ := by rw [← diag_real hB]
  have hn (i j : Fin 3) : ‖B j i‖ = ‖B i j‖ := by rw [← hB.apply j i, norm_star]
  constructor
  · intro i; fin_cases i <;> simp [representative]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [representative, hz, hd, hn 0 1, hn 0 2, hn 1 2]

private theorem representative_real (B : Three) (r : ℝ) :
    (representative B r).IsSymm ∧ ∀ i j, (representative B r i j).im = 0 := by
  constructor
  · unfold IsSymm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [representative]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [representative]

private theorem psd_at_lower (hB : B.PosSemidef) (hc : C.IsHermitian)
    (hd : sameData B C) (hl : reTriple C = lower B) : C.PosSemidef := by
  apply psd_of_minors hc
  · intro i
    rw [hd.1]
    exact (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  · intro i j
    rw [hd.1, hd.1, hd.2]
    exact psd_entry_norm_sq_le B hB i j
  · rw [det_re hc, hl]
    have he : (sigma C - diagProd C) / 2 ≤ lower C := le_max_right _ _
    rw [hd.lower_eq] at he
    linarith

private theorem realize_lower (hB : B.PosSemidef) (h : -rho B < lower B) :
    ∃ z : ℂ, ‖z‖ = ‖B 0 2‖ ∧ reTriple (representative B z) = lower B := by
  have hu : lower B ≤ rho B := (lower_le_triple hB).trans (abs_le.mp (triple_bounds hB.1)).2
  let r := ‖B 0 1‖ * ‖B 1 2‖
  have hr : 0 < r := by
    have hpos : 0 < r * ‖B 0 2‖ := show 0 < rho B by linarith
    exact pos_of_mul_pos_left hpos (norm_nonneg _)
  let x := lower B / r
  have hx : |x| ≤ ‖B 0 2‖ := by
    rw [show x = lower B / r from rfl, abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm]
    exact abs_le.mpr ⟨h.le, hu⟩
  have hv : 0 ≤ ‖B 0 2‖ ^ 2 - x ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  refine ⟨⟨x, √(‖B 0 2‖^2 - x^2)⟩, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    dsimp
    rw [← sq, ← sq, Real.sq_sqrt hv, add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  · rw [representative_triple]
    change r * (lower B / r) = lower B
    field_simp

/-- The first case includes the zero-product degeneration. -/
def boundary (C : Three) : Prop :=
  (C.IsSymm ∧ (∀ i j, (C i j).im = 0) ∧ reTriple C = -rho C) ∨
    (C.det = 0 ∧ C.rank ≤ 2)

theorem exists_lower_representative (hB : B.PosSemidef) :
    ∃ C : Three, C.PosSemidef ∧ sameData B C ∧ reTriple C = lower B ∧ boundary C := by
  rcases (le_max_left (-rho B) ((sigma B - diagProd B) / 2)).eq_or_lt with he | he
  · let z : ℂ := ((-‖B 0 2‖ : ℝ) : ℂ)
    have hd := representative_data hB.1 (z := z) (by simp [z])
    have ht : reTriple (representative B z) = -rho B := by
      rw [representative_triple]
      simp [z, rho]
    have hl : reTriple (representative B z) = lower B := ht.trans he
    have hs := representative_real B (-‖B 0 2‖)
    refine ⟨_, psd_at_lower hB (representative_herm B z) hd hl, hd, hl,
      Or.inl ⟨hs.1, hs.2, ?_⟩⟩
    simp only [rho, hd.2, ht]
  · obtain ⟨z, hz, hl⟩ := realize_lower hB he
    have hd := representative_data hB.1 hz
    have hc := representative_herm B z
    have hp := psd_at_lower hB hc hd hl
    have hb : lower B = (sigma B - diagProd B) / 2 :=
      max_eq_right (by exact (lt_of_not_ge (fun h => he.ne (max_eq_left h).symm)).le)
    have hdet : (representative B z).det = 0 := by
      apply Complex.ext
      · rw [det_re hc, hl, hb, Complex.zero_re]
        simp only [diagProd, sigma, hd.1, hd.2]
        ring
      · exact (Complex.nonneg_iff.mp hp.det_nonneg).2.symm
    exact ⟨_, hp, hd, hl, Or.inr ⟨hdet, rank_le_two_of_det_zero hc hdet⟩⟩

end
end RefinedBMV.Phase7
