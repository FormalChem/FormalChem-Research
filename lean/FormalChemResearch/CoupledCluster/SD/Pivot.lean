module

public import Mathlib

@[expose] public section


noncomputable section
open Matrix Module

namespace FormalChemResearch.CCSD

structure Pivot (ι τ : Type) (r : ℕ) where
  row : Function.Embedding (Fin r) ι
  col : Function.Embedding (Fin r) τ

namespace Pivot

variable {ι τ K R : Type} [Fintype ι] [Fintype τ] [Field K] [CommRing R] {r : ℕ}

def block (p : Pivot ι τ r) (M : Matrix ι τ R) := Matrix.submatrix M p.row p.col

omit [Fintype ι] in
theorem rank_le (p : Pivot ι τ r) (M : Matrix ι τ K) (h : (p.block M).det ≠ 0) :
    r ≤ M.rank := by
  have hr := M.rank_submatrix_le p.row p.col
  change (p.block M).rank ≤ _ at hr
  rwa [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at hr

omit [Fintype ι] in
theorem cols (M : Matrix ι τ K) (hr : M.rank = r) :
    ∃ a : Fin r ↪ τ, (M.submatrix id a).rank = r := by
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective a ha
  have hc : Fintype.card κ = r := by
    rw [← hr,Matrix.rank_eq_finrank_span_cols,← he]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := (Fintype.equivFinOfCardEq hc).symm
  let b : Fin r ↪ τ := ⟨a ∘ e,ha.comp e.injective⟩
  have hli : LinearIndependent K (M.submatrix id b).col := hi.comp e e.injective
  refine ⟨b,?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm.trans (Fintype.card_fin r)

theorem exists_of_rank (M : Matrix ι τ K) (hr : M.rank = r) :
    ∃ p : Pivot ι τ r, (p.block M).det ≠ 0 := by
  obtain ⟨a,ha⟩ := cols M hr
  obtain ⟨b,hb⟩ := cols (M.submatrix id a)ᵀ ((Matrix.rank_transpose _).trans ha)
  let p : Pivot ι τ r := ⟨b,a⟩
  refine ⟨p,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,Fintype.card_fin,
    ← Matrix.rank_transpose]
  exact hb

theorem factors (p : Pivot ι τ r) (M : Matrix ι τ K) (h : (p.block M).det ≠ 0)
    (hr : M.rank ≤ r) : ∃ A : Matrix ι (Fin r) K, M = A * M.submatrix p.row id := by
  let H := M.submatrix p.row id
  have hh : H.rank = r := by
    apply le_antisymm ((M.rank_submatrix_le _ _).trans hr)
    have hu := H.rank_submatrix_le id p.col
    change (p.block M).rank ≤ _ at hu
    rwa [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at hu
  have he : Submodule.span K (Set.range H.row) = Submodule.span K (Set.range M.row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨p.row i,rfl⟩
    · rw [← Matrix.rank_eq_finrank_span_row,← Matrix.rank_eq_finrank_span_row,hh]
      exact le_antisymm (p.rank_le M h) hr
  have hrow (i : ι) : ∃ c : Fin r → K, ∑ j, c j • H.row j = M.row i := by
    rw [← Submodule.mem_span_range_iff_exists_fun, he]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose A hA using hrow
  refine ⟨Matrix.of A,?_⟩
  ext i j
  have hu := congrFun (hA i) j
  rw [Finset.sum_apply] at hu
  exact hu.symm

theorem kill (p : Pivot ι τ r) (M : Matrix ι τ K) (h : (p.block M).det ≠ 0)
    (hr : M.rank ≤ r) (y : τ → K) (hy : ∀ i, M.mulVec y (p.row i) = 0) : M.mulVec y = 0 := by
  obtain ⟨A,hA⟩ := p.factors M h hr
  have he : (M.submatrix p.row id).mulVec y = 0 := funext hy
  conv_lhs => rw [hA,← Matrix.mulVec_mulVec,he,Matrix.mulVec_zero]

abbrev Omitted (p : Pivot ι τ r) := Subtype (fun i => i ∉ Set.range p.row) × Subtype (fun j => j ∉ Set.range p.col)

theorem omitted_card (p : Pivot ι τ r) [Fintype p.Omitted] :
    Fintype.card p.Omitted = (Fintype.card ι - r) * (Fintype.card τ - r) := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Fintype.card_subtype_compl,
    ← Fintype.card_congr (Equiv.ofInjective _ p.row.injective),
    ← Fintype.card_congr (Equiv.ofInjective _ p.col.injective),Fintype.card_fin]

def residual (p : Pivot ι τ r) (M : Matrix ι τ R) :=
  Matrix.det (p.block M) • M - M.submatrix id p.col * ((p.block M).adjugate * M.submatrix p.row id)

theorem residual_zero (p : Pivot ι τ r) (M : Matrix ι τ K) (h : (p.block M).det ≠ 0)
    (hr : M.rank ≤ r) : p.residual M = 0 := by
  obtain ⟨A,hA⟩ := p.factors M h hr
  have he : M.submatrix id p.col = A * p.block M := by
    conv_lhs => rw [hA,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  unfold residual
  rw [he, Matrix.mul_assoc,← Matrix.mul_assoc (p.block M),Matrix.mul_adjugate,
    Matrix.smul_mul,Matrix.one_mul, Matrix.mul_smul,← hA,sub_self]

omit [Fintype ι] in
theorem residual_rank (p : Pivot ι τ r) (M : Matrix ι τ K) (h : (p.block M).det ≠ 0)
    (hz : ∀ a : p.Omitted, p.residual M a.1.val a.2.val = 0) : M.rank = r := by
  have he : p.residual M = 0 := by
    ext i j
    by_cases hi : i ∈ Set.range p.row
    · obtain ⟨i,rfl⟩ := hi
      have e : (p.residual M).submatrix p.row id = 0 := by
        rw [residual, Matrix.submatrix_sub,Matrix.submatrix_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
          Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
        change _ - (p.block M * ((p.block M).adjugate * M.submatrix p.row id)) = _
        rw [← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,sub_self]
      exact congrArg (fun N => N i j) e
    by_cases hj : j ∈ Set.range p.col
    · obtain ⟨j,rfl⟩ := hj
      have e : (p.residual M).submatrix id p.col = 0 := by
        rw [residual, ← Matrix.mul_assoc,Matrix.submatrix_sub,Matrix.submatrix_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
          Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
        change _ - ((M.submatrix id p.col * (p.block M).adjugate) * p.block M) = _
        rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,sub_self]
      exact congrArg (fun N => N i j) e
    exact hz (⟨i,hi⟩,⟨j,hj⟩)
  rw [residual,sub_eq_zero] at he
  have e := congrArg ((p.block M).det⁻¹ • ·) he
  rw [inv_smul_smul₀ h,← Matrix.smul_mul] at e
  refine le_antisymm ?_ (p.rank_le M h)
  conv_lhs => rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (Fintype.card_fin r).le)

end Pivot
end FormalChemResearch.CCSD
