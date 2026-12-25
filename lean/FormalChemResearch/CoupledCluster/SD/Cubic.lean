module

public import FormalChemResearch.CoupledCluster.SD.Shift
public import FormalChemResearch.CoupledCluster.SD.Negative

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable (K : Type*) [Field K]

def recenter (d v : ℕ) : Poly K d v →ₐ[K] Poly K d v :=
  aeval (fun i => Sum.elim (S K) (centered K) i)

@[simp] theorem recenter_S {d v : ℕ} (a : Exc d v 1) :
    recenter K d v (S K a) = S K a := by
  rw [recenter, S, aeval_X]
  rfl

@[simp] theorem recenter_D {d v : ℕ} (b : Exc d v 2) :
    recenter K d v (D K b) = centered K b := by
  rw [recenter, D, aeval_X]
  rfl

@[simp] theorem recenter_centered {d v : ℕ} (b : Exc d v 2) :
    recenter K d v (centered K b) = D K b := by
  have h : recenter K d v (dividedSquare K b) = dividedSquare K b := by
    unfold dividedSquare
    rw [map_mul, show recenter K d v (C (2 : K)⁻¹) = C (2 : K)⁻¹ from
      (recenter K d v).commutes _, ← AlgHom.coe_toRingHom, map_wedge]
    simp [Function.comp_def]
  rw [centered, map_sub, map_mul, h, recenter_D, centered,
    show recenter K d v (C (3 : K)⁻¹) = C (3 : K)⁻¹ from (recenter K d v).commutes _, sub_sub_cancel]

def recenterEquiv (d v : ℕ) : Poly K d v ≃ₐ[K] Poly K d v :=
  let e : Poly K d v →ₐ[K] Poly K d v := recenter K d v
  have he : e.comp e = AlgHom.id K _ := by
    ext i : 1
    cases i with
    | inl a => exact (congrArg e (recenter_S K a)).trans (recenter_S K a)
    | inr b => exact (congrArg e (recenter_D K b)).trans (recenter_centered K b)
  AlgEquiv.ofAlgHom e e he he

def full33 : Exc 3 3 3 := let all : Occ 3 3 := ⟨Finset.univ, by simp⟩; (all, all)

theorem eq_full33 (z : Exc 3 3 3) : z = full33 :=
  (inside_self_iff z full33).mp ⟨Finset.subset_univ _, Finset.subset_univ _⟩

def opposite33 : Exc 3 3 1 ≃ Exc 3 3 2 where
  toFun := fun a => rest a full33 ⟨Finset.subset_univ _, Finset.subset_univ _⟩ rfl
  invFun := fun a => rest a full33 ⟨Finset.subset_univ _, Finset.subset_univ _⟩ rfl
  left_inv _ := Prod.ext (Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)))
    (Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)))
  right_inv _ := Prod.ext (Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)))
    (Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)))

theorem irreducible_wedge33 :
    Irreducible (wedge rfl (S K) (D K) full33) := by
  let c : Exc 3 3 1 →₀ K := Finsupp.equivFunOnFinite.symm
    (fun a => (-1 : K) ^ crossings a (opposite33 a))
  have hn (a) : c a ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hs : c.support = Finset.univ := by ext a; simp [hn]
  have hc : c.support.Nontrivial := by
    rw [← Finset.one_lt_card_iff_nontrivial, hs, Finset.card_univ, card_exc]
    decide
  have hi := irreducible_sumSMulXSMulY c hc (by
    intro r hr
    obtain ⟨a,ha,_⟩ := hc
    exact isUnit_iff_ne_zero.mpr (fun h => hn a (by simpa [h] using hr a)))
  let e := renameEquiv K (Equiv.sumCongr (Equiv.refl (Exc 3 3 1)) opposite33)
  have he : e (sumSMulXSMulY c) = wedge rfl (S K) (D K) full33 := by
    rw [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum, hs, map_sum, wedge]
    apply Finset.sum_congr rfl
    intro a _
    rw [dite_eq_left (show inside a full33 from ⟨Finset.subset_univ _, Finset.subset_univ _⟩),
      smul_eq_C_mul, map_mul, show e (C (c a)) = C (c a) from e.commutes _, map_mul]
    change C ((-1 : K) ^ crossings a (opposite33 a)) *
      (rename _ (X (Sum.inl a)) * rename _ (X (Sum.inr a))) = _
    rw [map_pow, map_neg, map_one, rename_X, rename_X]
    rfl
  rw [← he]
  exact hi.map e

variable [CharZero K]

theorem ccsd_33_cubic_irreducible : Irreducible (exterior K 3 3 3 full33) := by
  rw [exterior_three]
  have h : recenterEquiv K 3 3 (wedge rfl (S K) (D K) full33) =
      wedge rfl (S K) (centered K) full33 := by
    change (recenter K 3 3).toRingHom _ = _
    rw [map_wedge]
    simp [Function.comp_def]
  rw [← h]
  exact (irreducible_wedge33 K).map (recenterEquiv K 3 3)

omit [CharZero K] in
theorem ccsd_33_ideal : ccsdIdeal K 3 3 = Ideal.span {exterior K 3 3 3 full33} := by
  let i : EqIndex 3 3 := ⟨⟨3, by decide⟩, full33⟩
  have he : Set.range (ccsdEquations K 3 3) = {exterior K 3 3 3 full33} := by
    have heq : ccsdEquations K 3 3 i = exterior K 3 3 3 full33 := by
      have h : phase full33 = 0 := by decide +kernel
      simp [ccsdEquations, i, h]
    ext f
    constructor
    · rintro ⟨j,rfl⟩
      have hc : Fintype.card (EqIndex 3 3) = 1 := (card_eqIndex 3 3).trans (by decide)
      have hj := (Fintype.card_le_one_iff_subsingleton.mp hc.le).elim j i
      rw [hj, heq]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨i,heq⟩
  rw [ccsdIdeal, he]

theorem ccsd_33_geometrically_irreducible : (ccsdIdeal K 3 3).IsPrime := by
  rw [ccsd_33_ideal, Ideal.span_singleton_prime (ccsd_33_cubic_irreducible K).ne_zero]
  exact (ccsd_33_cubic_irreducible K).prime

variable [IsAlgClosed K]

theorem ccsd_33_dimension : krullDim (ccsdZeroLocus K 3 3) = 17 := by
  have hh := ccsd_krull_lower K 3 3
  rw [show ccsdEqs 3 3 = 1 by decide, show ccsdVars 3 3 = 18 by decide] at hh
  refine le_antisymm ?_ (by omega)
  have hp := ccsd_33_geometrically_irreducible K
  rw [krullDim_le_iff, ccsdZeroLocus, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, ccsd_33_ideal]
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_iff_ne_zero.mpr (ccsd_33_cubic_irreducible K).ne_zero)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, card_var, show ccsdVars 3 3 = 18 by decide] at h
  generalize ringKrullDim (Poly K 3 3 ⧸ Ideal.span {exterior K 3 3 3 full33}) = a at h ⊢
  cases a with
  | bot => exact bot_le
  | coe a =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_natCast, WithBot.coe_le_coe] at h
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    enat_to_nat
    omega

theorem ccsd_33_complete_intersection : IsCompleteIntersection (ccsdZeroLocus K 3 3) := by
  rw [IsCompleteIntersection, ccsd_33_dimension]
  decide

end FormalChemResearch.CCSD
