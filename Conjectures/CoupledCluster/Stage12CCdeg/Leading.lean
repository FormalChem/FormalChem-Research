import Mathlib

/-! The Laplace relation has linear coefficients. In a regular sequence the last
coefficient of every relation belongs to the ideal of its predecessors. -/
set_option maxHeartbeats 400000
noncomputable section
open MvPolynomial

namespace W4_CoupledCluster.Stage12CCdeg

abbrev Forms (K : Type) [Field K] := MvPolynomial (Fin 4) K
variable {K : Type} [Field K]

def singlesLinear (A : Fin 3 → Fin 4 → Fin 4 → K) (i : Fin 3) (j : Fin 4) : Forms K :=
  ∑ k, C (A i j k) * X k

def minor34 (S : Fin 3 → Fin 4 → Forms K) (a b c : Fin 4) : Forms K :=
  (Matrix.of fun i j => S i (![a,b,c] j)).det

def leading34 (S : Fin 3 → Fin 4 → Forms K) :=
  [minor34 S 1 2 3, minor34 S 0 2 3, minor34 S 0 1 3, minor34 S 0 1 2]

def singlesAt (A : Fin 3 → Fin 4 → Fin 4 → K) (x : Fin 4 → K) :
    Matrix (Fin 3) (Fin 4) K := Matrix.of fun i j => eval x (singlesLinear A i j)

/-- Every rank-deficient singles matrix gives a common zero at infinity
when its parameter is nonzero. -/
theorem leading34_vanish (A : Fin 3 → Fin 4 → Fin 4 → K) (x : Fin 4 → K)
    (hr : (singlesAt A x).rank ≤ 2) :
    ∀ p ∈ leading34 (singlesLinear A), eval x p = 0 := by
  have hm (a b c) : eval x (minor34 (singlesLinear A) a b c) = 0 := by
    rw [minor34, RingHom.map_det]
    change ((singlesAt A x).submatrix id (![a,b,c] : Fin 3 → Fin 4)).det = 0
    by_contra hn
    have hh := ((singlesAt A x).rank_submatrix_le id (![a,b,c] : Fin 3 → Fin 4)).trans hr
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hh
    omega
  intro p hp
  simp only [leading34, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> apply hm

private theorem relation34 (S : Fin 3 → Fin 4 → Forms K) (i : Fin 3) :
    minor34 S 0 1 2 * S i 3 =
      S i 0 * minor34 S 1 2 3 - S i 1 * minor34 S 0 2 3 + S i 2 * minor34 S 0 1 3 := by
  fin_cases i <;> simp [minor34, Matrix.det_fin_three] <;> ring

private def firstJet (K : Type) [Field K] : Ideal (Forms K) where
  carrier := {p | eval 0 p = 0 ∧ ∀ i, eval 0 (pderiv i p) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [map_add, hx.1, hy.1, zero_add],
      fun i => by rw [map_add, map_add, hx.2, hy.2, zero_add]⟩
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Derivation.leibniz, map_mul, map_add, hp.1, hp.2,
      mul_zero, zero_mul, zero_add, forall_const, and_self]

private theorem minor_jet (A : Fin 3 → Fin 4 → Fin 4 → K) (a b c : Fin 4) :
    minor34 (singlesLinear A) a b c ∈ firstJet K := by
  have h (i j) : constantCoeff (singlesLinear A i j) = 0 := by simp [singlesLinear]
  change eval 0 _ = 0 ∧ ∀ i, eval 0 (pderiv i _) = 0
  simp [minor34, Matrix.det_fin_three, Derivation.leibniz, h]

private theorem regular_last {R : Type} [CommRing R] (a b c d x : R)
    (hr : RingTheory.Sequence.IsRegular R [a,b,c,d])
    (hm : d * x ∈ Ideal.ofList [a,b,c]) : x ∈ Ideal.ofList [a,b,c] := by
  have h := hr.regular_mod_prev 3 (by simp)
  change IsSMulRegular (R ⧸ (Ideal.ofList [a,b,c] * ⊤ : Ideal R)) d at h
  rw [Ideal.mul_top] at h
  exact mem_of_isSMulRegular_quotient_of_smul_mem h hm

private theorem regular_first {R : Type} [CommRing R] [Nontrivial R] {a b c d : R}
    (hr : RingTheory.Sequence.IsRegular R [a,b,c,d]) : a ≠ 0 := by
  have h := ((RingTheory.Sequence.isRegular_cons_iff R a [b,c,d]).mp hr).1
  intro ha
  exact one_ne_zero (h (show a • (1:R) = a • (0:R) by simp [ha]))

private theorem relation_mem {R : Type} [CommRing R] (a b c d x u v w : R)
    (hr : RingTheory.Sequence.IsRegular R [a,b,c,d]) (h : d*x = u*a - v*b + w*c)
    (I : Ideal R) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) : x ∈ I := by
  let J := Ideal.ofList [a,b,c]
  have hj : J ≤ I := by
    apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  apply hj
  apply regular_last a b c d x hr
  rw [h]
  exact J.add_mem (J.sub_mem (J.mul_mem_left _ (Ideal.subset_span (by simp)))
    (J.mul_mem_left _ (Ideal.subset_span (by simp)))) (J.mul_mem_left _ (Ideal.subset_span (by simp)))

private theorem linear_jet (A : Fin 3 → Fin 4 → Fin 4 → K) (i : Fin 3) (j : Fin 4)
    (h : singlesLinear A i j ∈ firstJet K) : singlesLinear A i j = 0 := by
  have hv (k : Fin 4) : A i j k = 0 := by
    have hk : eval 0 (pderiv k (singlesLinear A i j)) = 0 := h.2 k
    simpa [singlesLinear, Derivation.leibniz, pderiv_X, Pi.single_apply] using hk
  simp [singlesLinear, hv]

/-- The cubic maximal minors of every linear 3 by 4 singles matrix fail regularity,
including all degenerate specializations. -/
theorem ccsd_34_leading_forms_not_regular (A : Fin 3 → Fin 4 → Fin 4 → K) :
    ¬ RingTheory.Sequence.IsRegular (Forms K) (leading34 (singlesLinear A)) := by
  intro hr
  let S := singlesLinear A
  unfold leading34 at hr
  have hz (i : Fin 3) : S i 3 = 0 := by
    apply linear_jet
    exact relation_mem (minor34 S 1 2 3) (minor34 S 0 2 3) (minor34 S 0 1 3)
      (minor34 S 0 1 2) (S i 3) (S i 0) (S i 1) (S i 2) hr (relation34 S i)
      (firstJet K) (minor_jet A 1 2 3) (minor_jet A 0 2 3) (minor_jet A 0 1 3)
  have he : minor34 S 1 2 3 = 0 := by simp [minor34, Matrix.det_fin_three, hz]
  exact regular_first hr he

end W4_CoupledCluster.Stage12CCdeg
