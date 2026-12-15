import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Foundation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {d m : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- The coordinates used for the entries of B in the path formula. -/
def inBasis {A : Mat} (hA : A.PosSemidef) : Mat ≃⋆ₐ[ℂ] Mat :=
  Unitary.conjStarAlgAut ℂ _ (star hA.1.eigenvectorUnitary)

theorem basis_psd {A B : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (inBasis hA B).PosSemidef :=
  hB.mul_mul_conjTranspose_same _

def defect (n m : ℕ) (A B : Mat) : ℝ :=
  (wordAvg n m A B).re - (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re

theorem basis_defect {A : Mat} (hA : A.PosSemidef) (B : Mat) (n m : ℕ) :
    defect n m A B = defect n m (diagonal (Complex.ofReal ∘ hA.1.eigenvalues))
      (inBasis hA B) := by
  have hD : inBasis hA A = diagonal (Complex.ofReal ∘ hA.1.eigenvalues) :=
    hA.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [← hD]
  unfold defect inBasis
  rw [evenTrace_unitary n m A B hA]
  simp only [Unitary.conjStarAlgAut_apply, wordAvg_unitary]

def mask (s : Fin d → Prop) [DecidablePred s] : Mat :=
  diagonal fun i => if s i then 1 else 0

theorem mask_sq (s : Fin d → Prop) [DecidablePred s] :
    mask s * mask s = mask s := by
  rw [mask, diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem mask_herm (s : Fin d → Prop) [DecidablePred s] : (mask s).IsHermitian := by
  apply isHermitian_diagonal_iff.mpr
  intro i
  split <;> simp [IsSelfAdjoint]

/-- The full spectral projection, with no simplicity condition on M. -/
def topProjection {A : Mat} (hA : A.PosSemidef) (M : ℝ) : Mat :=
  (inBasis hA).symm (mask (fun i => hA.1.eigenvalues i = M))

/-- One eigenline, so lower eigenvalues are counted with multiplicity. -/
def lineProjection {A : Mat} (hA : A.PosSemidef) (j : Fin d) : Mat :=
  (inBasis hA).symm (mask (fun i => i = j))

theorem top_idem {A : Mat} (hA : A.PosSemidef) (M : ℝ) :
    topProjection hA M * topProjection hA M = topProjection hA M := by
  rw [topProjection, ← map_mul, mask_sq]

theorem top_herm {A : Mat} (hA : A.PosSemidef) (M : ℝ) :
    (topProjection hA M).IsHermitian :=
  (isHermitian_iff_isSelfAdjoint.mp (mask_herm _)).map _

theorem line_idem {A : Mat} (hA : A.PosSemidef) (j : Fin d) :
    lineProjection hA j * lineProjection hA j = lineProjection hA j := by
  rw [lineProjection, ← map_mul, mask_sq]

theorem line_herm {A : Mat} (hA : A.PosSemidef) (j : Fin d) :
    (lineProjection hA j).IsHermitian :=
  (isHermitian_iff_isSelfAdjoint.mp (mask_herm _)).map _

theorem top_eigenspace {A : Mat} (hA : A.PosSemidef) (M : ℝ) :
    A * topProjection hA M = (M : ℂ) • topProjection hA M := by
  suffices inBasis hA (A * topProjection hA M) = inBasis hA ((M : ℂ) • topProjection hA M) from
    (inBasis hA).injective this
  have hD : inBasis hA A = diagonal (Complex.ofReal ∘ hA.1.eigenvalues) :=
    hA.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_mul, map_smul, hD, topProjection, StarAlgEquiv.apply_symm_apply,
    mask, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext i
  by_cases hi : hA.1.eigenvalues i = M <;> simp [hi]

def X {A : Mat} (hA : A.PosSemidef) (M : ℝ) (B : Mat) : Mat :=
  topProjection hA M * B * topProjection hA M

def Y {A : Mat} (hA : A.PosSemidef) (M : ℝ) (B : Mat) (j : Fin d) : Mat :=
  topProjection hA M * B * lineProjection hA j * B * topProjection hA M

theorem X_hermitian {A B : Mat} (hA : A.PosSemidef) (M : ℝ) (hb : B.IsHermitian) :
    (X hA M B).IsHermitian := by
  unfold IsHermitian X
  rw [conjTranspose_mul, conjTranspose_mul, hb.eq, (top_herm hA M).eq, Matrix.mul_assoc]

def leading {A : Mat} (hA : A.PosSemidef) (M : ℝ) (B : Mat) (m : ℕ) : ℝ :=
  ∑ j with hA.1.eigenvalues j < M, M / (M - hA.1.eigenvalues j) *
    ((X hA M B ^ (m-2) * Y hA M B j).trace).re

theorem compression_sign {A B : Mat} (hA : A.PosSemidef) (M : ℝ) (j : Fin d)
    (hm : 2 ≤ m) (hB : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) :
    0 ≤ ((X hA M B ^ (m-2) * Y hA M B j).trace).re ∧
    (((X hA M B ^ (m-2) * Y hA M B j).trace).re = 0 ↔
      X hA M B ^ (m-2) * (topProjection hA M * B * lineProjection hA j) = 0) := by
  have hb : B.IsHermitian := hB.elim (fun h => h.1) And.left
  have hx : (X hA M B ^ (m-2)).PosSemidef := by
    rcases hB with h | ⟨_, t, ht⟩
    · have hp := h.mul_mul_conjTranspose_same (topProjection hA M)
      rw [(top_herm hA M).eq] at hp
      exact hp.pow _
    · have hh := X_hermitian hA M hb
      rw [show m - 2 = (t-1) + (t-1) by omega, pow_add]
      simpa only [(hh.pow (t-1)).eq] using
        posSemidef_self_mul_conjTranspose (X hA M B ^ (t-1))
  let V := topProjection hA M * B * lineProjection hA j
  have hy : Y hA M B j = V * Vᴴ := by
    unfold V Y
    rw [conjTranspose_mul, conjTranspose_mul, (line_herm hA j).eq, hb.eq,
      (top_herm hA M).eq, ← Matrix.mul_assoc _ (lineProjection hA j),
      Matrix.mul_assoc _ (lineProjection hA j) (lineProjection hA j), line_idem, Matrix.mul_assoc]
  rw [hy, ← Matrix.mul_assoc, trace_mul_cycle]
  let W := X hA M B ^ (m-2)
  have ht := Complex.nonneg_iff.mp (hx.conjTranspose_mul_mul_same V).trace_nonneg
  refine ⟨ht.1, ?_⟩
  change (Vᴴ * W * V).trace.re = 0 ↔ W * V = 0
  constructor
  · intro hz
    have hc : (Vᴴ * W * V).trace = 0 := Complex.ext hz ht.2.symm
    have he : (CFC.sqrt W)ᴴ * CFC.sqrt W = W := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).1.eq,
        CFC.sqrt_mul_sqrt_self _ hx.nonneg]
    rw [← he, ← Matrix.mul_assoc Vᴴ (CFC.sqrt W)ᴴ (CFC.sqrt W),
      Matrix.mul_assoc _ (CFC.sqrt W) V,
      ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hc
    rw [← he, conjTranspose_mul_self_mul_eq_zero]
    exact hc
  · intro hz
    rw [Matrix.mul_assoc, hz, Matrix.mul_zero, trace_zero, Complex.zero_re]

theorem compression_nonneg {A B : Mat} (hA : A.PosSemidef) (M : ℝ) (j : Fin d)
    (hm : 2 ≤ m) (hB : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) :
    0 ≤ ((X hA M B ^ (m-2) * Y hA M B j).trace).re := by
  exact (compression_sign hA M j hm hB).1

theorem leading_nonneg {A B : Mat} (hA : A.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hm : 2 ≤ m) (hB : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) :
    0 ≤ leading hA M B m := by
  refine sum_nonneg fun j hj => mul_nonneg ?_ (compression_nonneg hA M j hm hB)
  exact div_nonneg hM.le (sub_nonneg.mpr (mem_filter.mp hj).2.le)

theorem sum_lower_projections {A : Mat} (hA : A.PosSemidef) {M : ℝ}
    (hmax : IsGreatest (Set.range hA.1.eigenvalues) M) :
    (∑ j with hA.1.eigenvalues j < M, lineProjection hA j) = 1 - topProjection hA M := by
  have he : (∑ j with hA.1.eigenvalues j < M, mask (fun i => i = j)) =
      (1 : Mat) - mask (fun i => hA.1.eigenvalues i = M) := by
    ext i l
    rw [Matrix.sum_apply]
    by_cases hi : i = l
    · subst l
      rcases (hmax.2 (show hA.1.eigenvalues i ∈ Set.range hA.1.eigenvalues from
        ⟨i,rfl⟩)).eq_or_lt with h | h
      · simp [mask, h]
      · simp [mask, h, h.ne]
    · simp [mask, diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]
  simpa only [map_sum, map_sub, map_one, topProjection, lineProjection] using
    congrArg (inBasis hA).symm he

private theorem pow_annihilates {H V : Mat} (hh : H.IsHermitian) (k : ℕ)
    (he : H^k * V = 0) : H * V = 0 := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul] at he
    rw [he, Matrix.mul_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using he
    | succ k =>
      apply ih
      rw [pow_succ', pow_succ' H k, Matrix.mul_assoc, Matrix.mul_assoc] at he
      rw [pow_succ', Matrix.mul_assoc]
      apply (conjTranspose_mul_self_mul_eq_zero H (H^k * V)).mp
      rw [hh.eq, Matrix.mul_assoc]
      exact he

/-- A concrete sufficient condition for strict positivity of the leading constant. -/
theorem leading_pos_of_coupling {A B : Mat} (hA : A.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hmax : IsGreatest (Set.range hA.1.eigenvalues) M) (hm : 2 ≤ m)
    (hB : B.PosSemidef ∨ (B.IsHermitian ∧ Even m))
    (hc : X hA M B * (topProjection hA M * B * (1 - topProjection hA M)) ≠ 0) :
    0 < leading hA M B m := by
  have hb : B.IsHermitian := hB.elim (fun h => h.1) And.left
  have hh := X_hermitian hA M hb
  refine (leading_nonneg hA hM hm hB).lt_of_ne ?_
  intro hz
  apply hc
  rw [← sum_lower_projections hA hmax, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hp (l : Fin d) (hl : l ∈ univ.filter (fun i => hA.1.eigenvalues i < M)) :
      0 < M / (M - hA.1.eigenvalues l) := div_pos hM (sub_pos.mpr (mem_filter.mp hl).2)
  have hz' := (sum_eq_zero_iff_of_nonneg (fun l hl =>
    mul_nonneg (hp l hl).le (compression_nonneg hA M l hm hB))).mp hz.symm j hj
  apply pow_annihilates hh (m-2)
  exact (compression_sign hA M j hm hB).2.mp
    ((mul_eq_zero.mp hz').resolve_left (hp j hj).ne')

end
end RefinedBMV.Phase7
