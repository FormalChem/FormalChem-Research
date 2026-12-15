import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Conjectures.CoupledCluster.Stage12CCdeg.Plane

/-! A full square evaluation minor in degree 27 suffices. This avoids assuming
that a census of rational points tests geometric emptiness.

Reproduction of the external determinant input, using zero-based indices.
For each p = 101, 41, 61 start r at 35471. Update r to
(1664525 r + 1013904223) mod 2^32 before each draw, and take (r / 256) mod p
with integer division. Read three draws at a time as (a,b,c). Skip repetitions.
Evaluate B at plane(1,a,b,c). Retain the first 4060 points at which the five
principal blocks obtained by deleting the following sets are all invertible.

    [3,4,8,24]  [0,1,16,31]  [2,17,32,47]  [10,23,37,52]  [4,26,30,48]

For each block M append the strict upper triangle of Pf(M) M⁻¹ in lexicographic
order. By Pfaffian cofactor expansion each entry is a signed principal
54-Pfaffian. Keep the first 4060 columns. The resulting determinants in row
order of acceptance are 27, 29, 53 respectively. These are external inputs.
The proofs below give the implication from such a determinant and the
Pfaffian square identities over the target field. -/

noncomputable section
open Matrix

namespace W4_CoupledCluster.Stage12CCdeg

open CCInfiniteFamiliesAndPfaffian

abbrev Powers (n : ℕ) := ↥((Finset.univ : Finset (Fin 4)).finsuppAntidiag n)
abbrev Exponents := Powers 27

theorem degree27_count : Fintype.card Exponents = 4060 := by
  rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin]
  decide +kernel

def powersAt {R : Type} [CommRing R] (n : ℕ) (x : Fin 4 → R) (m : Powers n) : R :=
  ∏ i, x i ^ m.val i

theorem powersAt_nonzero {K : Type} [Field K] (n : ℕ) (x : Fin 4 → K) (hx : x ≠ 0) :
    powersAt n x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let m : Powers n := ⟨Finsupp.single i n, Finset.mem_finsuppAntidiag.mpr
    ⟨by simp [Finsupp.single_apply], Finset.subset_univ _⟩⟩
  intro hz
  have h := congrFun hz m
  have hm : powersAt n x m = x i ^ n := by simp [m, powersAt, Finsupp.single_apply]
  exact (pow_ne_zero n hi) (hm.symm.trans h)

/-- The columns are the coefficients of selected principal Pfaffians.
The square identity specifies what must be checked about these columns. -/
structure PfaffianData where
  rows : Exponents → Fin 54 → Fin 60
  coeff : Matrix Exponents Exponents ℤ

def PfaffianData.squareIdentity (P : PfaffianData) (K : Type) [Field K] : Prop :=
  ∀ (x : Fin 4 → K) (j : Exponents),
    ((z511FiberMatrix (plane x)).submatrix (P.rows j) (P.rows j)).det =
      (powersAt 27 x ᵥ* (Int.castRingHom K).mapMatrix P.coeff) j ^ 2

def evalMatrix (T : Exponents → Fin 4 → ℤ) (P : PfaffianData) :=
  (Matrix.of fun i => powersAt 27 (T i)) * P.coeff

theorem evalMatrix_apply (T : Exponents → Fin 4 → ℤ) (P : PfaffianData) (i j : Exponents) :
    evalMatrix T P i j = (powersAt 27 (T i) ᵥ* P.coeff) j := rfl

private theorem full_rank {K : Type} [Field K] (P : PfaffianData)
    (hs : P.squareIdentity K) (hd : ((Int.castRingHom K).mapMatrix P.coeff).det ≠ 0)
    (x : Fin 4 → K) (hx : x ≠ 0) : 54 ≤ (z511FiberMatrix (plane x)).rank := by
  have hn : (powersAt 27 x ᵥ* (Int.castRingHom K).mapMatrix P.coeff) ≠ 0 := by
    intro h
    exact hd (Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, powersAt_nonzero 27 x hx, h⟩)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have h := (z511FiberMatrix (plane x)).rank_submatrix_le (P.rows j) (P.rows j)
  rw [rank_of_det_ne_zero (by rw [hs]; exact pow_ne_zero 2 hj), Fintype.card_fin] at h
  exact h

theorem b8_rank54_on_L_over_Fp {p : ℕ} [Fact (Nat.Prime p)]
    (T : Exponents → Fin 4 → ℤ) (P : PfaffianData)
    (hs : P.squareIdentity (ZMod p)) (hd : ((evalMatrix T P).det : ZMod p) ≠ 0)
    (x : Fin 4 → ZMod p) (hx : x ≠ 0) : 54 ≤ (z511FiberMatrix (plane x)).rank := by
  apply full_rank P hs _ x hx
  rw [← RingHom.map_det]
  rw [evalMatrix, det_mul, Int.cast_mul] at hd
  exact (mul_ne_zero_iff.mp hd).2

/-- Full evaluation rank modulo any prime lifts before passing to the
algebraic closure. Evaluation points need not form a prescribed grid. -/
theorem rank54_charZero_of_evaluation {p : ℕ} {K : Type} [Field K] [CharZero K]
    (T : Exponents → Fin 4 → ℤ) (P : PfaffianData)
    (hs : P.squareIdentity K) (hd : ((evalMatrix T P).det : ZMod p) ≠ 0)
    (x : Fin 4 → K) (hx : x ≠ 0) : 54 ≤ (z511FiberMatrix (plane x)).rank := by
  apply full_rank P hs _ x hx
  rw [← RingHom.map_det]
  apply Int.cast_ne_zero.mpr
  intro h
  exact hd (by rw [evalMatrix,det_mul,h,mul_zero,Int.cast_zero])

end W4_CoupledCluster.Stage12CCdeg
