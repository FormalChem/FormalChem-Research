import Interfaces

/-! # Energy functional: zero characterisation and strict positivity

Ported from `phase5_design/probes_5b/Energy.lean` to narrow imports, against the
corrected `energy` (whole-`max` exponent). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d n m : ℕ}

theorem energy_zero (m : ℕ) (K B : Mat d) (h : B.IsHermitian) :
    energy m K B h = 0 ↔ Commute K B := by
  let b := h.eigenvalues
  let e := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary)
  let X := e K
  have hd : e B = diagonal (Complex.ofReal ∘ b) := h.conjStarAlgAut_star_eigenvectorUnitary
  have he : Commute K B ↔ ∀ i j, X i j = 0 ∨ b j = b i := by
    rw [commute_iff_eq, ← e.injective.eq_iff]
    change e (K * B) = e (B * K) ↔ _
    rw [map_mul, map_mul, hd, ← Matrix.ext_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm ((Complex.ofReal ∘ b) i),
      ← sub_eq_zero, ← mul_sub, mul_eq_zero, sub_eq_zero]
    simp [X]
  rw [he]
  let f (i j : Fin d) := ‖X i j‖^2 * (b j - b i)^2 * (max |b i| |b j|) ^ (m - 2)
  have hn (i j : Fin d) : 0 ≤ f i j := by unfold f; positivity
  change (∑ i, ∑ j, f i j) = 0 ↔ _
  constructor
  · intro hsum i j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))).mp hsum i (Finset.mem_univ i)
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hn i j)).mp hz j (Finset.mem_univ j)
    by_contra! hne
    have hgap := sub_ne_zero.mpr hne.2
    have ha : 0 < max |b i| |b j| := by
      by_cases h1 : b i = 0
      · have hj : b j ≠ 0 := h1 ▸ hne.2
        exact lt_of_lt_of_le (abs_pos.mpr hj) (le_max_right _ _)
      exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
    have hp := norm_pos_iff.mpr hne.1
    have hg : 0 < (b j - b i)^2 := sq_pos_of_ne_zero hgap
    exact (show 0 < f i j from mul_pos (mul_pos (pow_pos hp _) hg) (pow_pos ha _)).ne' hz'
  · intro he
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases he i j with hi|hj
    · simp [f,hi]
    · simp [f,hj]

theorem strict_centered {H K B : Mat d} {c r : ℝ} (hm : 3 ≤ m)
    (hc : centered m H K c r) (h : B.IsHermitian) (hne : ¬ Commute H B) :
    0 < Real.exp c * r^2 * energy m K B h / (8 * m * ((m : ℝ)+1)) := by
  obtain ⟨_,_,hr,_,rfl⟩ := hc
  have h1 : Commute (c • (1 : Mat d)) B := (Commute.one_left B).smul_left c
  have hr' : 0 < r := hr.lt_of_ne (by
    intro heq
    exact hne (by simpa [← heq] using h1))
  have he : 0 ≤ energy m K B h := by
    unfold energy
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have he' : 0 < energy m K B h :=
    he.lt_of_ne (fun hz => hne (h1.add_left (((energy_zero _ _ _ _).mp hz.symm).smul_left r)))
  have hm' : 0 < m := by omega
  positivity

end
end RefinedBMV.Phase5R3
