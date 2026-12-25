module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Matrix

namespace FormalChemResearch.CoupledCluster.Trivectors

noncomputable section

variable {K : Type*} [Field K]

/-- Coordinates on a four-plane in the order 01, 02, 03, 12, 13, 23. -/
structure Two (K : Type*) where
  p : K
  q : K
  r : K
  s : K
  t : K
  u : K

namespace Two

def skew (a : Two K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![0,a.p,a.q,a.r], ![-a.p,0,a.s,a.t], ![-a.q,-a.s,0,a.u], ![-a.r,-a.t,-a.u,0]]

def dual (a : Two K) : Two K := Two.mk a.u (-a.t) a.s a.r (-a.q) a.p

def coeff (a : Two K) : Fin 6 → K := fun i => ![a.p, a.q, a.r, a.s, a.t, a.u] i

theorem skew_diag (a : Two K) (i : Fin 4) : a.skew i i = 0 := by fin_cases i <;> rfl

theorem skew_flip (a : Two K) (i j : Fin 4) : a.skew i j = -a.skew j i := by
  fin_cases i <;> fin_cases j <;> simp [skew]

end Two

/-- In the order U,W the trivector is e₀₁₂ + ∑ eᵢ ∧ bᵢ + δ.
The signed complementary coefficients d satisfy wⱼ ∧ δ = dⱼ vol_W. -/
structure Coords (K : Type*) where
  b : (i : Fin 3) → Two K
  d : (j : Fin 4) → K

abbrev Mixed := Prod (Fin 3) (Fin 4)
abbrev PairIndex := Sum (Fin 6) (Mixed ⊕ Fin 3)
abbrev ww (i : Fin 6) : PairIndex := Sum.inl i
abbrev uw (i : Fin 3) (j : Fin 4) : PairIndex := Sum.inr (.inl (i,j))
abbrev uu (i : Fin 3) : PairIndex := Sum.inr (.inr i)

namespace Coords

variable (a : Coords K)

/-- The first three contractions have independent Λ²U components.
The other four rows record contractions into U∧W and Λ²W. -/
def tailMatrix : Matrix (Fin 4) (Mixed ⊕ Fin 4 × Fin 4) K :=
  Matrix.of fun (k : Fin 4) => Sum.elim (fun z => (a.b z.1).skew k z.2)
    (fun z => (if k = z.1 then a.d z.2 else 0) - if k = z.2 then a.d z.1 else 0)

def supportDim : ℕ := 3 + Matrix.rank a.tailMatrix

def cross (x y : Mixed) : K :=
  let c (i : Fin 3) : K := (a.b i).dual.skew x.2 y.2
  !![0, -c 2, c 1; c 2, 0, -c 0; -c 1, c 0, 0] x.1 y.1

/-- Matrix of η ↦ ω ∧ η. Columns use the pair basis WW, UW, UU.
The WW output uses e₀₁₂ ∧ wₖ ∧ wₗ. The remaining rows pair with
UW and the cyclic complementary pairs of U using the seven-volume. -/
def psi : Matrix PairIndex PairIndex K :=
  Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) K)
    (Matrix.of fun i => Sum.elim (fun _ => 0) (fun j => (a.b j).coeff i))
    (Matrix.of (Sum.elim (fun _ _ => 0) (fun i j => (a.b i).dual.coeff j)))
    (fromBlocks (Matrix.of a.cross)
      (Matrix.of fun x i => if x.1 = i then a.d x.2 else 0)
      (Matrix.of fun i x => if x.1 = i then a.d x.2 else 0) 0)

theorem cross_diag (i : Fin 3) (k l : Fin 4) : a.cross (i,k) (i,l) = 0 := by
  fin_cases i <;> rfl

theorem cross_symm (x y : Mixed) : a.cross x y = a.cross y x := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := y
  fin_cases i <;> fin_cases j <;> simp [cross, Two.skew_flip _ k l]

theorem cross_repeat (i j : Fin 3) (k : Fin 4) : a.cross (i,k) (j,k) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [cross, Two.skew_diag]

end Coords

section Minors

variable {R C I J : Type} [Fintype C] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {M : Matrix R C K} {r : I → R} {c : I → C} {s : J → R} {t : J → C}

omit [Fintype C] in
theorem join_minor (h : (M.submatrix r c).det ≠ 0) (g : (M.submatrix s t).det ≠ 0)
    (z : ∀ i j, M (r i) (t j) = 0) :
    (M.submatrix (Sum.elim r s) (Sum.elim c t)).det ≠ 0 := by
  have he : M.submatrix (Sum.elim r s) (Sum.elim c t) =
      fromBlocks (M.submatrix r c) 0 (M.submatrix s c) (M.submatrix s t) := by
    ext i j
    cases i <;> cases j
    · rfl
    · exact z _ _
    · rfl
    · rfl
  rw [he, det_fromBlocks_zero₁₂]
  exact mul_ne_zero h g

theorem minor_bound (h : (M.submatrix r c).det ≠ 0) : Fintype.card I ≤ M.rank := by
  rw [← rank_of_det_ne_zero h]
  exact M.rank_submatrix_le _ _

omit [DecidableEq I] in
theorem row_bound [Fintype R] (M : Matrix R C K) (f : I → R)
    (h : ∀ i, M.row i = 0 ∨ ∃ j, M.row i = M.row (f j)) : M.rank ≤ Fintype.card I := by
  apply le_trans _ (M.submatrix f id).rank_le_card_height
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases h i with hi | ⟨j,hj⟩
  · rw [hi]
    exact Submodule.zero_mem _
  · rw [hj]
    exact Submodule.subset_span ⟨j,rfl⟩

end Minors

namespace Coords

variable (a : Coords K)

theorem base_minor : (a.psi.submatrix ww ww).det ≠ 0 := by
  change (1 : Matrix (Fin 6) (Fin 6) K).det ≠ 0
  simp

theorem psi_rank_ge_six : 6 ≤ a.psi.rank := by
  simpa using minor_bound a.base_minor

theorem cross_bound {n : ℕ} (i : Fin 3) (k : Fin n → Fin 4) (v : Fin n → Mixed)
    (h : (Matrix.of fun r s => a.cross (i, k r) (v s)).det ≠ 0) :
    6 + 2 * n ≤ a.psi.rank := by
  let p := fun r => uw i (k r)
  let q := fun r => uw (v r).1 (v r).2
  have hp : (a.psi.submatrix p q).det ≠ 0 := h
  have hq : (a.psi.submatrix q p).det ≠ 0 := by
    have he : a.psi.submatrix q p = (a.psi.submatrix p q)ᵀ := by
      ext r s
      exact a.cross_symm (v r) (i, k s)
    rw [he, det_transpose]
    exact hp
  have hx := join_minor hp hq (fun r s => a.cross_diag i (k r) (k s))
  have hb := minor_bound (join_minor a.base_minor hx (by
    intro r s
    cases s <;> rfl))
  simpa [two_mul] using hb

theorem pure_tail_bound (l : Fin 4) (hl : a.d l ≠ 0) : 12 ≤ a.psi.rank := by
  let v := fun i => uw i l
  have h : (a.psi.submatrix v uu).det ≠ 0 := by
    change (Matrix.of (fun i j : Fin 3 => if i = j then a.d l else 0)).det ≠ 0
    simp [det_fin_three, hl]
  have h' : (a.psi.submatrix uu v).det ≠ 0 := by
    change (Matrix.of (fun i j : Fin 3 => if j = i then a.d l else 0)).det ≠ 0
    simp [det_fin_three, hl]
  have hx := join_minor h a.base_minor (fun _ _ => rfl)
  have hb := minor_bound (join_minor hx h' (by
    rintro (i|i) j
    · exact a.cross_repeat i j l
    · rfl))
  simpa using hb

end Coords

end

end FormalChemResearch.CoupledCluster.Trivectors
