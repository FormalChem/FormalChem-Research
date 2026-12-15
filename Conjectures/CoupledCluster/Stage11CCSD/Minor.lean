import Mathlib

/-! Integral principal minor certificates via symplectic elimination. -/

namespace W4_CoupledCluster.Stage11CCSD

open Matrix
variable {m n k : ℕ}

abbrev SparseRow (n : ℕ) := List (Fin n × ℤ)

def dotRow (r : SparseRow n) (f : Fin n → ℤ) : ℤ :=
  (r.map fun p => p.2 * f p.1).sum

def entry (r : SparseRow n) (j : Fin n) : ℤ :=
  (r.map fun p => if p.1 = j then p.2 else 0).sum

def sparse (r : Fin m → SparseRow n) : Matrix (Fin m) (Fin n) ℤ :=
  .of fun i j => entry (r i) j

theorem dotRow_eq (r : SparseRow n) (f : Fin n → ℤ) :
    dotRow r f = ∑ j, entry r j * f j := by
  induction r with
  | nil => simp [dotRow, entry]
  | cons p r ih =>
    simp only [dotRow, entry, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at *
    rw [ih]

def checkAll (P : Fin m → Fin n → Bool) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all (P i)

theorem checkAll_sound {P : Fin m → Fin n → Prop} [∀ i j, Decidable (P i j)]
    (h : checkAll (fun i j => decide (P i j)) = true) : ∀ i j, P i j := by
  simpa [checkAll, List.all_eq_true] using h

def symplectic (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ :=
  fromBlocks 0 1 (-1) 0

theorem det_symplectic (k : ℕ) : (symplectic k).det = 1 := by
  let T : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ := fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) 0 1 1
  have ht : T.det = 1 := by simp [T]
  have h : symplectic k * T = fromBlocks 1 1 (-1) 0 := by
    simp [symplectic, T, fromBlocks_multiply]
  rw [← mul_one (symplectic k).det, ← ht, ← det_mul, h, det_fromBlocks_one₁₁, ht]
  simp

structure MinorCertificate (m n k : ℕ) where
  rows : Vector (Fin m) n
  order : Equiv.Perm (Fin n)
  split : Fin n ≃ (Fin k ⊕ Fin k)
  lower : Vector (SparseRow n) n

namespace MinorCertificate

def minor (c : MinorCertificate m n k) (B : Matrix (Fin m) (Fin m) ℤ) :=
  B.submatrix c.rows.get c.rows.get

def pairing (c : MinorCertificate m n k) (i j : Fin n) : ℤ :=
  dotRow (c.lower.get i) fun a =>
    dotRow (c.lower.get j) fun b => symplectic k (c.split a) (c.split b)

theorem det_eq_one (c : MinorCertificate m n k) (B : Matrix (Fin m) (Fin m) ℤ)
    (ht : ∀ i j : Fin n, i < j → entry (c.lower.get i) j = 0)
    (hd : ∀ i : Fin n, entry (c.lower.get i) i = 1)
    (h : ∀ i j, c.minor B (c.order i) (c.order j) = c.pairing i j) :
    (c.minor B).det = 1 := by
  let L := sparse c.lower.get
  let J := (symplectic k).submatrix c.split c.split
  have hL : L.det = 1 := by
    rw [det_of_isLowerTriangular L (fun i j hij => ht i j hij)]
    simp [L, sparse, hd]
  have he : (c.minor B).submatrix c.order c.order = L * (J * Lᵀ) := by
    ext i j
    rw [submatrix_apply, h, pairing, dotRow_eq, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [dotRow_eq, Matrix.mul_apply]
    exact congrArg (fun z => L i a * z) (Finset.sum_congr rfl fun b _ => mul_comm _ _)
  rw [← det_submatrix_equiv_self c.order (c.minor B), he, det_mul, det_mul, det_transpose,
    hL, show J.det = 1 from (det_submatrix_equiv_self c.split _).trans (det_symplectic k),
    one_mul, one_mul]

theorem rank_lower (c : MinorCertificate m n k) (B : Matrix (Fin m) (Fin m) ℤ)
    (h : (c.minor B).det = 1) : n ≤ (B.map (Int.castRingHom ℚ)).rank := by
  have hn : ((B.map (Int.castRingHom ℚ)).submatrix c.rows.get c.rows.get).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (c.minor B)).det ≠ 0
    rw [← RingHom.map_det, h, map_one]
    exact one_ne_zero
  have hr := (B.map (Int.castRingHom ℚ)).rank_submatrix_le c.rows.get c.rows.get
  rwa [rank_of_det_ne_zero hn, Fintype.card_fin] at hr

end MinorCertificate

theorem rank_upper (B : Matrix (Fin m) (Fin m) ℤ) (r : Fin m → SparseRow m)
    (K : Matrix (Fin m) (Fin n) ℤ) (p : Fin n → Fin m)
    (hB : ∀ i j, B i j = entry (r i) j)
    (hz : ∀ i j, dotRow (r i) (fun a => K a j) = 0)
    (hp : ∀ i j, K (p i) j = if i = j then 1 else 0) :
    (B.map (Int.castRingHom ℚ)).rank + n ≤ m := by
  have h : B * K = 0 := by
    ext i j
    simp only [Matrix.mul_apply, hB, Matrix.zero_apply]
    rw [← dotRow_eq, hz]
  have hq := congrArg (fun T => T.map (Int.castRingHom ℚ)) h
  rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at hq
  have he : (K.map (Int.castRingHom ℚ)).submatrix p id = 1 := by
    ext i j
    simp [hp, Matrix.one_apply]
  have hr := (K.map (Int.castRingHom ℚ)).rank_submatrix_le p id
  rw [he, rank_one, Fintype.card_fin] at hr
  have hu := rank_add_rank_le_card_of_mul_eq_zero hq
  rw [Fintype.card_fin] at hu
  omega

end W4_CoupledCluster.Stage11CCSD
