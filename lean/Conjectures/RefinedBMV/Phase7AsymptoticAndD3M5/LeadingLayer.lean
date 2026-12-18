import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Spectral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {d m : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- Sum over all slots of the distinguished lower index. All other slots
range over the entire top eigenspace, independently and with repetitions. -/
def complexLayer (a : Fin d → ℝ) (M : ℝ) (B : Mat) (m : ℕ) (j : Fin d) : ℂ :=
  ∑ i : Fin m, ∑ p : Fin m → Fin d with p i = j ∧ ∀ l, l ≠ i → a (p l) = M,
    pathWeight B p

def layerSum (a : Fin d → ℝ) (M : ℝ) (B : Mat) (m : ℕ) (j : Fin d) : ℝ :=
  ∑ i : Fin m, ∑ p : Fin m → Fin d with p i = j ∧ ∀ l, l ≠ i → a (p l) = M,
    (pathWeight B p).re

/-- When the distinguished index is below the top, each ordered path is counted once. -/
theorem complexLayer_unmarked (a : Fin d → ℝ) (M : ℝ) (B : Mat) (m : ℕ)
    (j : Fin d) (hj : a j < M) :
    complexLayer a M B m j =
      ∑ p : Fin m → Fin d with ∃ i, p i = j ∧ ∀ l, l ≠ i → a (p l) = M,
        pathWeight B p := by
  simp only [complexLayer, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  split
  · next h =>
      obtain ⟨i, hi, ht⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · exact ite_eq_left ⟨hi, ht⟩
      · intro l _ hl
        apply ite_eq_right
        intro he
        exact hj.ne (he.1 ▸ ht l hl)
  · next h =>
      exact sum_eq_zero fun i _ => ite_eq_right fun hi => h ⟨i, hi⟩

private theorem marked_prod (U V : Mat) (i : Fin m) :
    (List.ofFn (fun l => if l = i then V else U)).prod =
      U ^ i.val * V * U ^ (m - 1 - i.val) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero => simp [List.ofFn_const]
    | succ i =>
      simp only [ite_eq_right (Fin.succ_ne_zero i).symm,
        Fin.succ_inj, ih, Fin.val_succ, pow_succ', Matrix.mul_assoc]
      rw [show m + 1 - 1 - (i.val + 1) = m - 1 - i.val by omega]

private theorem marked_trace (U V : Mat) (i : Fin m) :
    (List.ofFn (fun l => if l = i then V else U)).prod.trace = (U ^ (m-1) * V).trace := by
  rw [marked_prod, trace_mul_cycle, ← pow_add,
    show m - 1 - i.val + i.val = m - 1 by omega]

theorem complexLayer_trace (a : Fin d → ℝ) (M : ℝ) (B : Mat) (hm : 1 ≤ m) (j : Fin d) :
    complexLayer a M B m j =
      m * (((mask (fun t => a t = M) * B) ^ (m-1) * (mask (fun t => t = j) * B)).trace) := by
  let U := mask (fun t => a t = M) * B
  let V := mask (fun t => t = j) * B
  have hi (i : Fin m) :
      (∑ p : Fin m → Fin d with p i = j ∧ ∀ l, l ≠ i → a (p l) = M, pathWeight B p)
        = (U ^ (m-1) * V).trace := by
    rw [← marked_trace U V i, trace_prod_path hm, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    let W (l : Fin m) := if l = i then V else U
    let ok (l : Fin m) : Prop := if l = i then p l = j else a (p l) = M
    classical
    have hw (l : Fin m) : W l (p l) (p (finRotate m l)) =
        if ok l then B (p l) (p (finRotate m l)) else 0 := by
      by_cases h : l = i <;> simp [ok, W, V, U, mask, h, diagonal_mul]
    have ho : (∀ l ∈ univ, ok l) ↔ p i = j ∧ ∀ l, l ≠ i → a (p l) = M := by
      constructor
      · intro h
        exact ⟨by simpa [ok] using h i (mem_univ _), fun l hl => by
          simpa [ok, hl] using h l (mem_univ _)⟩
      · rintro ⟨h, h'⟩ l _
        by_cases hl : l = i <;> simp [ok, hl, h, h']
    change _ = (∏ l, W l (p l) (p (finRotate m l)))
    simp only [hw, prod_ite_zero, ho, ← pathWeight_rotate]
  simp only [complexLayer, hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem compressed_trace (P Q B : Mat) (hp : P * P = P) (k : ℕ) :
    ((P * B) ^ (k+1) * (Q * B)).trace =
      ((P * B * P) ^ k * (P * B * Q * B * P)).trace := by
  have he (s : ℕ) : (P * B) ^ (s+1) = (P * B * P) ^ s * (P * B) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ih, pow_succ (P * B * P)]
      simp only [Matrix.mul_assoc, show P * (P * B) = P * B by rw [← Matrix.mul_assoc, hp]]
  have hfix : P * (P * B) ^ (k+1) = (P * B) ^ (k+1) := by
    rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc P P, hp]
  calc
    _ = ((P * B) ^ (k+1) * (Q * B) * P).trace := by
      rw [trace_mul_cycle, hfix]
    _ = _ := by rw [he]; simp only [Matrix.mul_assoc]

theorem complexLayer_identity {A : Mat} (hA : A.PosSemidef) (M : ℝ) (B : Mat)
    (hm : 2 ≤ m) (j : Fin d) :
    complexLayer hA.1.eigenvalues M (inBasis hA B) m j =
      m * ((X hA M B ^ (m-2) * Y hA M B j).trace) := by
  rw [complexLayer_trace _ _ _ (by omega), X, Y, ← compressed_trace _ _ _ (top_idem hA M),
    show m - 2 + 1 = m - 1 by omega]
  have htrace (Z : Mat) : (inBasis hA Z).trace = Z.trace := trace_conj _ _
  conv_rhs => rw [← htrace]
  simp only [map_mul, map_pow, topProjection, lineProjection, StarAlgEquiv.apply_symm_apply]

theorem leading_layer_identity {A : Mat} (hA : A.PosSemidef) (M : ℝ) (B : Mat)
    (hm : 2 ≤ m) (j : Fin d) :
    layerSum hA.1.eigenvalues M (inBasis hA B) m j =
      m * ((X hA M B ^ (m-2) * Y hA M B j).trace).re := by
  have h := congrArg Complex.re (complexLayer_identity hA M B hm j)
  simpa only [complexLayer, layerSum, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using h

/-- The entire complex sum, with no marking or real-part operator on the paths. -/
theorem leading_multiset_identity {A B : Mat} (hA : A.PosSemidef) (M : ℝ) (j : Fin d)
    (hj : hA.1.eigenvalues j < M) (hm : 2 ≤ m)
    (hB : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) :
    (∑ p : Fin m → Fin d with ∃ i, p i = j ∧ ∀ l, l ≠ i → hA.1.eigenvalues (p l) = M,
      pathWeight (inBasis hA B) p) =
        ((m * ((X hA M B ^ (m-2) * Y hA M B j).trace).re : ℝ) : ℂ) ∧
      0 ≤ m * ((X hA M B ^ (m-2) * Y hA M B j).trace).re := by
  refine ⟨?_, mul_nonneg (Nat.cast_nonneg _) (compression_nonneg hA M j hm hB)⟩
  have hb : B.IsHermitian := hB.elim (fun h => h.1) And.left
  have hx := X_hermitian hA M hb
  have hy : (Y hA M B j).IsHermitian := by
    unfold IsHermitian Y
    simp only [conjTranspose_mul, hb.eq, (top_herm hA M).eq, (line_herm hA j).eq,
      Matrix.mul_assoc]
  have ht : (X hA M B ^ (m-2) * Y hA M B j).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (X hA M B ^ (m-2) * Y hA M B j).trace = _
    rw [← trace_conjTranspose, conjTranspose_mul, hy.eq, (hx.pow _).eq, trace_mul_comm]
  rw [← complexLayer_unmarked _ _ _ _ _ hj, complexLayer_identity _ _ _ hm,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  exact congrArg ((m : ℂ) * ·) (Complex.ext rfl ht)

theorem leading_layer_nonneg {A B : Mat} (hA : A.PosSemidef) (M : ℝ) (j : Fin d)
    (hm : 2 ≤ m) (hB : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) :
    0 ≤ layerSum hA.1.eigenvalues M (inBasis hA B) m j := by
  rw [leading_layer_identity hA M B hm]
  exact mul_nonneg (Nat.cast_nonneg _) (compression_nonneg hA M j hm hB)

end
end RefinedBMV.Phase7
