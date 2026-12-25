module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.Ring

@[expose] public section
namespace FormalChemResearch.CoupledCluster.Certificate
open Matrix
variable {m n r c : ℕ}

abbrev Row (n : ℕ) := List (Fin n × ℤ)

def value : Row n → Fin n → ℤ
  | [], _ => 0
  | (i,a)::xs, j => (if i = j then a else 0) + value xs j

def integrate (f : Fin n → ℤ) : Row n → ℤ
  | [] => 0
  | (i,a)::xs => a * f i + integrate f xs

theorem dot (f : Fin n → ℤ) (xs : Row n) :
    ∑ j, value xs j * f j = integrate f xs := by
  induction xs with
  | nil => simp [value, integrate]
  | cons x xs ih =>
    simp [value, integrate, add_mul, Finset.sum_add_distrib, ih, ite_mul]

def sparse (a : Fin m → Row n) : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i => value (a i)

def pairing (e : Fin n ≃ Fin m ⊕ Fin m) (x y : Row n) : ℤ :=
  integrate (fun j => integrate (fun i => J (Fin m) ℤ (e i) (e j)) x) y

theorem factor (a : Fin n → Row n) (e : Fin n ≃ Fin m ⊕ Fin m)
    (B : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, B i j = pairing e (a i) (a j))
    (hl : ∀ i j, i < j → value (a i) j = 0) (hd : ∀ i, value (a i) i = 1) :
    B.det = 1 := by
  have he : B = sparse a * (J (Fin m) ℤ).submatrix e e * (sparse a)ᵀ := by
    ext i j
    rw [h, Matrix.mul_apply]
    simp only [transpose_apply, Matrix.mul_apply, submatrix_apply, sparse, of_apply]
    simp_rw [mul_comm _ (value (a j) _), dot]
    rfl
  have ht : (sparse a).IsLowerTriangular := fun i j hij => hl i j hij
  have hd' : (sparse a).det = 1 := by
    rw [det_of_isLowerTriangular _ ht]
    exact Finset.prod_eq_one fun i _ => hd i
  rw [he, det_mul, det_mul, det_transpose, det_submatrix_equiv_self, hd',
    SymplecticGroup.det_eq_one (SymplecticGroup.J_mem _ _), one_mul, one_mul]

theorem annihilate (a : Fin n → Row n) (b : Fin n → Row c)
    (h : ∀ i j, integrate (fun k => value (b k) j) (a i) = 0) :
    sparse a * sparse b = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  exact (dot (fun k => value (b k) j) (a i)).trans (h i j)

theorem exact_rank (K : Type*) [Field K] (B : Matrix (Fin n) (Fin n) ℤ)
    (rows : Fin r → Fin n) (N : Matrix (Fin n) (Fin c) ℤ) (p : Fin c → Fin n)
    (hr : r + c = n) (hd : (B.submatrix rows rows).det = 1)
    (hk : B * N = 0) (hp : ∀ i j, N (p i) j = if i = j then 1 else 0) :
    (B.map (Int.castRingHom K)).rank = r := by
  let f := Int.castRingHom K
  have low : r ≤ (B.map f).rank := by
    have h : ((B.map f).submatrix rows rows).det ≠ 0 := by
      change (f.mapMatrix (B.submatrix rows rows)).det ≠ 0
      rw [← RingHom.map_det, hd, map_one]
      exact one_ne_zero
    have ht := (B.map f).rank_submatrix_le rows rows
    rwa [rank_of_det_ne_zero h, Fintype.card_fin] at ht
  have hi : c ≤ (N.map f).rank := by
    have h : (N.map f).submatrix p id = 1 := by
      ext i j
      simp [hp, Matrix.one_apply, apply_ite f]
    have ht := (N.map f).rank_submatrix_le p id
    rwa [h, rank_one, Fintype.card_fin] at ht
  have ht := rank_mul_ge (B.map f) (N.map f)
  have hz : B.map f * N.map f = 0 := by
    rw [← Matrix.map_mul, hk, Matrix.map_zero _ (map_zero f)]
  rw [hz, rank_zero, Fintype.card_fin] at ht
  change (B.map f).rank = r
  omega

end FormalChemResearch.CoupledCluster.Certificate
