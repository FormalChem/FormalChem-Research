module

public import FormalChemResearch.CoupledCluster.SD.Classification

public section
namespace FormalChemResearch.CCSD
open MvPolynomial
variable {d v k p q : ℕ} {K : Type} [Field K] [CharZero K]

theorem wedge_chart {R : Type*} [CommRing R] (hk : k = p + q)
    (A : Exc d v p → R) (B : Exc d v q → R) (z : Exc d v k) :
    wedge hk A B z = CoupledCluster.wedge A B z := by
  classical
  unfold wedge CoupledCluster.wedge
  have hu (m : ℕ) : (Finset.univ : Finset (Exc d v m)) =
      (Finset.univ : Finset (CoupledCluster.Exc d v m)) := by
    exact congrArg (@Fintype.elems (Exc d v m)) (Subsingleton.elim _ _)
  erw [← hu p, ← hu q]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : inside a z
  · rw [dite_eq_left h]
    let b := rest a z h hk
    have hb : CoupledCluster.merge a b z :=
      ⟨Finset.union_sdiff_of_subset h.1, Finset.union_sdiff_of_subset h.2,
        Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
    erw [Finset.sum_eq_single b, ite_eq_left hb]
    · exact (mul_assoc _ _ _).symm
    · intro y _ hy
      apply ite_eq_right
      rintro ⟨h₁,h₂,h₃,h₄⟩
      apply hy
      exact Prod.ext (Subtype.ext (by
        change y.1.val = z.1.val \ a.1.val
        rw [← h₁, Finset.union_sdiff_cancel_left h₃])) (Subtype.ext (by
        change y.2.val = z.2.val \ a.2.val
        rw [← h₂, Finset.union_sdiff_cancel_left h₄]))
    · simp
  · rw [dite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro b _
    apply ite_eq_right
    rintro ⟨h₁,h₂,_⟩
    exact h ⟨h₁ ▸ Finset.subset_union_left, h₂ ▸ Finset.subset_union_left⟩

theorem coefficient_chart (k : ℕ) :
    exterior K d v k = CoupledCluster.coefficient (d := d) (v := v) (K := K) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    funext z
    match k with
    | 0 => erw [exterior, CoupledCluster.coefficient]; rfl
    | 1 => erw [exterior, CoupledCluster.coefficient]; rfl
    | 2 => erw [exterior_two, dividedSquare, wedge_chart, CoupledCluster.coefficient]; rfl
    | n+3 =>
      erw [exterior, ih (n+2) (by omega), ih (n+1) (by omega), wedge_chart, wedge_chart,
        CoupledCluster.coefficient, map_ofNat, Nat.cast_add, Nat.cast_one,
        show (n : K) + 1 + 2 = n + 3 by ring]
      rfl

theorem locus_chart (d v : ℕ) (K : Type) [Field K] [CharZero K] :
    ccsdZeroLocus K d v = zeroLocus K (CoupledCluster.equations d v K) := by
  ext x
  erw [mem_iff_exterior, CoupledCluster.equations, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, aeval_eq_eval, coefficient_chart]
  constructor
  · rintro h _ ⟨k,hk,_,z,rfl⟩
    exact h k hk z
  · intro h k hk z
    have hd := Finset.card_le_univ z.1.val
    rw [z.1.property, Fintype.card_fin] at hd
    exact h _ ⟨k,hk,hd,z,rfl⟩

theorem reduced_dimension [IsAlgClosed K] (d v : ℕ) :
    CoupledCluster.reducedDim (CoupledCluster.equations d v K) =
      (krullDim (ccsdZeroLocus K d v) : WithBot ℕ∞) := by
  unfold CoupledCluster.reducedDim
  erw [← vanishingIdeal_zeroLocus_eq_radical (K := K), ← locus_chart]
  let I := vanishingIdeal K (ccsdZeroLocus K d v)
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : Poly K d v) ∈ I := by rw [h]; trivial
    have := mem_vanishingIdeal_iff.mp h1 0 (zero_mem K d v)
    simp at this
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have hu := ambient_bound I
  have hl : 0 ≤ ringKrullDim (MvPolynomial (Var d v) K ⧸ I) := ringKrullDim_nonneg_of_nontrivial
  unfold krullDim
  change ringKrullDim (MvPolynomial (Var d v) K ⧸ I) = _
  generalize ringKrullDim (MvPolynomial (Var d v) K ⧸ I) = a at hu hl ⊢
  cases a with
  | bot => simp at hl
  | coe a =>
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe] at hu
    rw [← WithBot.coe_natCast, WithBot.unbotD_coe, ENat.natCast_toNat (ne_of_lt (hu.trans_lt
      (ENat.natCast_lt_top _)))]

end FormalChemResearch.CCSD
