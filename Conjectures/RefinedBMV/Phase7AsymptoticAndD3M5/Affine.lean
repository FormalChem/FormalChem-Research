import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Endpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {B C : Three}

def fiveSum (n : ℕ) (a : Fin 3 → ℝ) (B : Three) : ℝ :=
  ((n+4).choose 4 : ℝ) * ∑ p : Fin 5 → Fin 3,
    (pathWeight B p).re * deltaKernel n 5 (a ∘ p)

theorem fiveSum_eq (n : ℕ) {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (B : Three) :
    fiveSum n a B = ((n+4).choose 4 : ℝ) *
      defect n 5 (diagonal (Complex.ofReal ∘ a)) B := by
  rw [defect, path_expansion_re _ _ (by decide) a ha]
  rfl

private theorem fiveSum_affine (n : ℕ) {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hB : B.PosSemidef) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ C : Three, C.IsHermitian → sameData B C →
      fiveSum n a C = u + v * reTriple C := by
  choose b c h using path_five_affine hB
  let w (p : Fin 5 → Fin 3) := deltaKernel n 5 (a ∘ p)
  have hw (p : Fin 5 → Fin 3) : 0 ≤ w p :=
    deltaKernel_nonneg n 5 (by decide) _ fun j => ha (p j)
  refine ⟨((n+4).choose 4 : ℝ) * ∑ p, b p * w p,
    ((n+4).choose 4 : ℝ) * ∑ p, c p * w p, ?_, ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p _ => mul_nonneg (h p).1 (hw p))
  · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p _ => mul_nonneg (h p).2.1 (hw p))
  · intro C hc hd
    rw [fiveSum, mul_assoc _ (∑ p, c p * w p), ← mul_add, sum_mul, ← sum_add_distrib]
    refine congrArg (fun r : ℝ => ((n+4).choose 4 : ℝ) * r) ?_
    refine sum_congr rfl fun p _ => ?_
    rw [(h p).2.2 C hc hd]
    unfold w
    ring

/-- Two fixed evaluations of the path sum depend only on the diagonal and the
entry moduli of B. The imaginary representative has vanishing real triple. -/
def A0 (n : ℕ) (a : Fin 3 → ℝ) (B : Three) : ℝ :=
  fiveSum n a (representative B (‖B 0 2‖ * Complex.I))

/-- The slope is taken to be zero if the phase is immaterial (rho = 0). -/
def A1_coeff (n : ℕ) (a : Fin 3 → ℝ) (B : Three) : ℝ :=
  (fiveSum n a (representative B ‖B 0 2‖) - A0 n a B) / rho B

theorem d3_m5_affine_family (n : ℕ) {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hB : B.PosSemidef) :
    0 ≤ A0 n a B ∧ 0 ≤ A1_coeff n a B ∧
      ∀ C : Three, C.IsHermitian → sameData B C →
        ((n+4).choose 4 : ℝ) * defect n 5 (diagonal (Complex.ofReal ∘ a)) C =
          A0 n a B + A1_coeff n a B * reTriple C := by
  obtain ⟨u,v,hu,hv,he⟩ := fiveSum_affine n ha hB
  have hu' : A0 n a B = u := by
    rw [A0, he _ (representative_herm _ _) (representative_data hB.1 (by simp)),
      representative_triple]
    simp
  have hv' : A1_coeff n a B = v * rho B / rho B := by
    rw [A1_coeff, he _ (representative_herm _ _) (representative_data hB.1 (by simp)),
      representative_triple, hu', add_sub_cancel_left, rho, Complex.ofReal_re]
  rw [hu', hv']
  have hr : 0 ≤ rho B := by unfold rho; positivity
  refine ⟨hu, div_nonneg (mul_nonneg hv hr) hr, fun C hc hd => ?_⟩
  rw [← fiveSum_eq n ha, he C hc hd]
  by_cases hz : rho B = 0
  · have hn := triple_bounds hc
    rw [show rho C = rho B by simp only [rho, hd.2], hz, abs_nonpos_iff] at hn
    simp [hn]
  · rw [mul_div_cancel_right₀ _ hz]

theorem d3_m5_affine_diagonal (n : ℕ) {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hB : B.PosSemidef) :
    0 ≤ A0 n a B ∧ 0 ≤ A1_coeff n a B ∧
      ((n+4).choose 4 : ℝ) * defect n 5 (diagonal (Complex.ofReal ∘ a)) B =
      A0 n a B + A1_coeff n a B * reTriple B := by
  obtain ⟨u,v,h⟩ := d3_m5_affine_family n ha hB
  exact ⟨u,v,h B hB.1 (.refl _)⟩

/-- In the eigenbasis of A the coefficients use only diagonal entries and moduli.
The defect on the left uses the original matrices. -/
theorem d3_m5_affine_cos_decomp (n : ℕ) {A : Three} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    let a := hA.1.eigenvalues
    let D := inBasis hA B
    0 ≤ A0 n a D ∧ 0 ≤ A1_coeff n a D ∧
      ((n+4).choose 4 : ℝ) *
        ((wordAvg n 5 A B).re - (((A ^ ((n : ℝ) / 5) * B) ^ 5).trace).re) =
        A0 n a D + A1_coeff n a D * reTriple D := by
  have h := d3_m5_affine_diagonal n hA.eigenvalues_nonneg (basis_psd hA hB)
  rw [← basis_defect] at h
  simpa only [defect, Nat.cast_ofNat] using h

end
end RefinedBMV.Phase7
