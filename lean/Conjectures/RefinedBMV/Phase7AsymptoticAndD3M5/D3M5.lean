import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Affine

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {B C : Three}

private theorem five_count_pos (n : ℕ) : 0 < ((n+4).choose 4 : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n+4)

theorem d3_m5_min_diagonal {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hB : B.PosSemidef) :
    ∃ D : Three, D.PosSemidef ∧ sameData B D ∧ reTriple D = lower B ∧ boundary D ∧
      ∀ C : Three, C.PosSemidef → sameData B C → ∀ n : ℕ,
        defect n 5 (diagonal (Complex.ofReal ∘ a)) D ≤
        defect n 5 (diagonal (Complex.ofReal ∘ a)) C := by
  obtain ⟨D, hD, hd, hl, hb⟩ := exists_lower_representative hB
  refine ⟨D,hD,hd,hl,hb,fun C hc he n => ?_⟩
  obtain ⟨_, hv, h⟩ := d3_m5_affine_family n ha hB
  apply le_of_mul_le_mul_left _ (five_count_pos n)
  rw [h D hD.1 hd, h C hc.1 he, hl, ← he.lower_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (lower_le_triple hc) hv) _

/-- A single feasible matrix at the lower endpoint minimizes every defect
in this phase family. The boundary classification refers to the eigenbasis. -/
theorem d3_m5_min_at_lower_endpoint {A : Three} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ D : Three, D.PosSemidef ∧ sameData (inBasis hA B) (inBasis hA D) ∧
      reTriple (inBasis hA D) = lower (inBasis hA B) ∧ boundary (inBasis hA D) ∧
      ∀ C : Three, C.PosSemidef → sameData (inBasis hA B) (inBasis hA C) → ∀ n : ℕ,
        defect n 5 A D ≤ defect n 5 A C := by
  obtain ⟨D, hD, hd, hl, hb, he⟩ :=
    d3_m5_min_diagonal hA.eigenvalues_nonneg (basis_psd hA hB)
  refine ⟨(inBasis hA).symm D, ?_, ?_⟩
  · rw [inBasis, Unitary.conjStarAlgAut_symm]
    exact hD.mul_mul_conjTranspose_same _
  · rw [StarAlgEquiv.apply_symm_apply]
    refine ⟨hd, hl, hb, fun C hc hf n => ?_⟩
    rw [basis_defect hA, basis_defect hA C, StarAlgEquiv.apply_symm_apply]
    exact he _ (basis_psd hA hc) hf n

theorem d3_m5_half_space_diagonal {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hB : B.PosSemidef)
    (hs : diagProd B ≤ sigma B) (n : ℕ) :
    0 ≤ defect n 5 (diagonal (Complex.ofReal ∘ a)) B := by
  have ht : 0 ≤ reTriple B :=
    le_trans (le_trans (div_nonneg (sub_nonneg.mpr hs) (by norm_num : (0 : ℝ) ≤ 2))
      (le_max_right _ _)) (lower_le_triple hB)
  obtain ⟨hu, hv, he⟩ := d3_m5_affine_diagonal n ha hB
  apply nonneg_of_mul_nonneg_right _ (five_count_pos n)
  rw [he]
  exact add_nonneg hu (mul_nonneg hv ht)

/-- The half-space uses B in the eigenbasis of A, including when A is singular. -/
theorem d3_m5_unconditional_of_sigma_ge_prod {A : Three} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hs : diagProd (inBasis hA B) ≤ sigma (inBasis hA B)) (n : ℕ) :
    (((A ^ ((n : ℝ) / 5) * B) ^ 5).trace).re ≤ (wordAvg n 5 A B).re := by
  have h := d3_m5_half_space_diagonal hA.eigenvalues_nonneg (basis_psd hA hB) hs n
  rw [← basis_defect, defect, sub_nonneg] at h
  simpa only [Nat.cast_ofNat] using h

end
end RefinedBMV.Phase7
