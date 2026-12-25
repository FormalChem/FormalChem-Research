module

public import FormalChemResearch.CoupledCluster.Incidence.Fibre

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open MvPolynomial Matrix
open CCSD (krullDim krullDim_mono)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def pair4List : Fin 6 → Pair 4 :=
  ![mkPair 0 1, mkPair 0 2, mkPair 0 3, mkPair 1 2, mkPair 1 3, mkPair 2 3]

def pairEquiv4 : Pair 4 ≃ Fin 6 :=
  (Equiv.ofBijective pair4List (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · have h : ∀ i j : Fin 6, (pair4List i).val = (pair4List j).val → i = j := by decide +kernel
      intro i j hij; exact h i j (congrArg Subtype.val hij)
    · rw [Fintype.card_fin, card_pair]; decide)).symm

theorem pairEquiv4_symm_eq (i : Fin 6) : pairEquiv4.symm i = pair4List i := rfl

theorem pairEquiv4_val (p : Pair 4) : (pairEquiv4 p).val = pairOrdinal 4 p := by
  have h : ∀ i : Fin 6, pairOrdinal 4 (pair4List i) = i.val := by decide +kernel
  have h1 := h (pairEquiv4 p)
  rw [← pairEquiv4_symm_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

def pair5List : Fin 10 → Pair 5 :=
  ![mkPair 0 1, mkPair 0 2, mkPair 0 3, mkPair 0 4, mkPair 1 2, mkPair 1 3, mkPair 1 4, mkPair 2 3, mkPair 2 4, mkPair 3 4]

def pairEquiv5 : Pair 5 ≃ Fin 10 :=
  (Equiv.ofBijective pair5List (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · have h : ∀ i j : Fin 10, (pair5List i).val = (pair5List j).val → i = j := by decide +kernel
      intro i j hij; exact h i j (congrArg Subtype.val hij)
    · rw [Fintype.card_fin, card_pair]; decide)).symm

theorem pairEquiv5_symm_eq (i : Fin 10) : pairEquiv5.symm i = pair5List i := rfl

theorem pairEquiv5_val (p : Pair 5) : (pairEquiv5 p).val = pairOrdinal 5 p := by
  have h : ∀ i : Fin 10, pairOrdinal 5 (pair5List i) = i.val := by decide +kernel
  have h1 := h (pairEquiv5 p)
  rw [← pairEquiv5_symm_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

theorem bool_xor_sign (b₁ b₂ : Bool) :
    (if (b₁ ^^ b₂) then (-1 : ℤ) else 1) = (if b₁ then -1 else 1) * (if b₂ then -1 else 1) := by
  cases b₁ <;> cases b₂ <;> rfl

/-- Fast combinatorial sign of 4 indices in `Fin 4`: `±1` if pairwise distinct, `0` otherwise. -/
def invSign4 (a0 a1 a2 a3 : Fin 4) : ℤ :=
  if a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a1 = a2 ∨ a1 = a3 ∨ a2 = a3 then 0
  else
    let parity :=
      decide (a1 < a0) ^^ decide (a2 < a0) ^^ decide (a3 < a0) ^^
      decide (a2 < a1) ^^ decide (a3 < a1) ^^ decide (a3 < a2)
    if parity then -1 else 1

theorem invSign4_eq_perm_sign (τ : Equiv.Perm (Fin 4)) :
    (invSign4 (τ 0) (τ 1) (τ 2) (τ 3) : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
  have hZ : invSign4 (τ 0) (τ 1) (τ 2) (τ 3) = (Equiv.Perm.sign τ : ℤ) := by
    have hno_eq : ¬ (τ 0 = τ 1 ∨ τ 0 = τ 2 ∨ τ 0 = τ 3 ∨ τ 1 = τ 2 ∨ τ 1 = τ 3 ∨ τ 2 = τ 3) := by
      simp [τ.injective.eq_iff]
    unfold invSign4
    rw [ite_eq_right (fun h => (hno_eq h).elim)]
    let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
    have hS : S = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide +kernel
    have hprod_bool : (if (decide (τ 1 < τ 0) ^^ decide (τ 2 < τ 0) ^^ decide (τ 3 < τ 0) ^^
          decide (τ 2 < τ 1) ^^ decide (τ 3 < τ 1) ^^ decide (τ 3 < τ 2))
        then (-1 : ℤ) else 1) =
        ∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1 := by
      rw [hS]
      simp only [bool_xor_sign, decide_eq_true_eq]
      repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]
      dsimp only
      ac_rfl
    rw [hprod_bool]
    have hprod : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (Equiv.Perm.sign τ : ℤ) * (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hvand := Matrix.det_vandermonde (fun i : Fin 4 => (i.val : ℤ))
      have hvand_perm := Matrix.det_vandermonde (fun i : Fin 4 => ((τ i).val : ℤ))
      have hmat : Matrix.vandermonde (fun i : Fin 4 => ((τ i).val : ℤ)) =
          (Matrix.vandermonde (fun i : Fin 4 => (i.val : ℤ))).submatrix τ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_permute, hvand] at hvand_perm
      have hrew (f : Fin 4 → ℤ) :
          (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
          ∏ p ∈ S, (f p.2 - f p.1) := by
        rw [hS, Fin.prod_univ_four]
        have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
        have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
        have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
        have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
        rw [h0, h1, h2, h3]
        repeat rw [Finset.prod_insert (by decide)]
        simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
        ac_rfl
      rw [hrew, hrew] at hvand_perm
      exact hvand_perm.symm
    have hprod2 : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
          (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hflip : ∀ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ)) =
          (if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
            (if τ p.1 < τ p.2 then ((τ p.2 : ℤ) - (τ p.1 : ℤ)) else ((τ p.1 : ℤ) - (τ p.2 : ℤ))) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
        by_cases hτ : τ p.1 < τ p.2
        · have hng : ¬ τ p.2 < τ p.1 := not_lt.mpr (le_of_lt hτ)
          simp [hτ, hng]
        · have hgt : τ p.2 < τ p.1 := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
          simp [hτ, hgt]
      rw [Finset.prod_congr rfl hflip, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij
        (fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
          split_ifs with h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          dsimp only at heq
          split_ifs at heq with ha hb hb
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).1) (τ.injective (Prod.mk.inj heq).2)
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).2) (τ.injective (Prod.mk.inj heq).1))
        (fun q hq => by
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          by_cases h : τ.symm q.1 < τ.symm q.2
          · refine ⟨(τ.symm q.1, τ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
            simp [hqlt]
          · have hne : τ.symm q.1 ≠ τ.symm q.2 := fun he => ne_of_lt hqlt (τ.symm.injective he)
            have hgt : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
            refine ⟨(τ.symm q.2, τ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
            simp [not_lt.mpr (le_of_lt hqlt)])
        (fun p _ => by split_ifs <;> rfl)
    have hnz : (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      omega
    exact (mul_right_cancel₀ hnz (hprod.symm.trans hprod2)).symm
  exact_mod_cast hZ

/-- Fast combinatorial sign of 5 indices in `Fin 5`: `±1` if pairwise distinct, `0` otherwise. -/
def invSign5 (a0 a1 a2 a3 a4 : Fin 5) : ℤ :=
  if a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨
     a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨
     a2 = a3 ∨ a2 = a4 ∨ a3 = a4 then 0
  else
    let parity :=
      decide (a1 < a0) ^^ decide (a2 < a0) ^^ decide (a3 < a0) ^^ decide (a4 < a0) ^^
      decide (a2 < a1) ^^ decide (a3 < a1) ^^ decide (a4 < a1) ^^
      decide (a3 < a2) ^^ decide (a4 < a2) ^^ decide (a4 < a3)
    if parity then -1 else 1

theorem invSign5_eq_perm_sign (τ : Equiv.Perm (Fin 5)) :
    (invSign5 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
  have hZ : invSign5 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) = (Equiv.Perm.sign τ : ℤ) := by
    have hno_eq : ¬ (τ 0 = τ 1 ∨ τ 0 = τ 2 ∨ τ 0 = τ 3 ∨ τ 0 = τ 4 ∨
        τ 1 = τ 2 ∨ τ 1 = τ 3 ∨ τ 1 = τ 4 ∨ τ 2 = τ 3 ∨ τ 2 = τ 4 ∨ τ 3 = τ 4) := by
      simp [τ.injective.eq_iff]
    unfold invSign5
    rw [ite_eq_right (fun h => (hno_eq h).elim)]
    let S : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)
    have hS : S = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
      decide +kernel
    have hprod_bool : (if (decide (τ 1 < τ 0) ^^ decide (τ 2 < τ 0) ^^ decide (τ 3 < τ 0) ^^
          decide (τ 4 < τ 0) ^^ decide (τ 2 < τ 1) ^^ decide (τ 3 < τ 1) ^^
          decide (τ 4 < τ 1) ^^ decide (τ 3 < τ 2) ^^ decide (τ 4 < τ 2) ^^ decide (τ 4 < τ 3))
        then (-1 : ℤ) else 1) =
        ∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1 := by
      rw [hS]
      simp only [bool_xor_sign, decide_eq_true_eq]
      repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]
      dsimp only
      ac_rfl
    rw [hprod_bool]
    have hprod : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (Equiv.Perm.sign τ : ℤ) * (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hvand := Matrix.det_vandermonde (fun i : Fin 5 => (i.val : ℤ))
      have hvand_perm := Matrix.det_vandermonde (fun i : Fin 5 => ((τ i).val : ℤ))
      have hmat : Matrix.vandermonde (fun i : Fin 5 => ((τ i).val : ℤ)) =
          (Matrix.vandermonde (fun i : Fin 5 => (i.val : ℤ))).submatrix τ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_permute, hvand] at hvand_perm
      have hrew (f : Fin 5 → ℤ) :
          (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
          ∏ p ∈ S, (f p.2 - f p.1) := by
        rw [hS, Fin.prod_univ_five]
        have h0 : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
        have h1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
        have h2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
        have h3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
        have h4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
        rw [h0, h1, h2, h3, h4]
        repeat rw [Finset.prod_insert (by decide)]
        simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
        ac_rfl
      rw [hrew, hrew] at hvand_perm
      exact hvand_perm.symm
    have hprod2 : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
          (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hflip : ∀ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ)) =
          (if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
            (if τ p.1 < τ p.2 then ((τ p.2 : ℤ) - (τ p.1 : ℤ)) else ((τ p.1 : ℤ) - (τ p.2 : ℤ))) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
        by_cases hτ : τ p.1 < τ p.2
        · have hng : ¬ τ p.2 < τ p.1 := not_lt.mpr (le_of_lt hτ)
          simp [hτ, hng]
        · have hgt : τ p.2 < τ p.1 := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
          simp [hτ, hgt]
      rw [Finset.prod_congr rfl hflip, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij
        (fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
          split_ifs with h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          dsimp only at heq
          split_ifs at heq with ha hb hb
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).1) (τ.injective (Prod.mk.inj heq).2)
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).2) (τ.injective (Prod.mk.inj heq).1))
        (fun q hq => by
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          by_cases h : τ.symm q.1 < τ.symm q.2
          · refine ⟨(τ.symm q.1, τ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
            simp [hqlt]
          · have hne : τ.symm q.1 ≠ τ.symm q.2 := fun he => ne_of_lt hqlt (τ.symm.injective he)
            have hgt : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
            refine ⟨(τ.symm q.2, τ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
            simp [not_lt.mpr (le_of_lt hqlt)])
        (fun p _ => by split_ifs <;> rfl)
    have hnz : (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      omega
    exact (mul_right_cancel₀ hnz (hprod.symm.trans hprod2)).symm
  exact_mod_cast hZ

end FormalChemResearch.CoupledCluster.Ordered.Incidence
