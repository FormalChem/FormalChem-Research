module

public import FormalChemResearch.CoupledCluster.SD.Strata
public import FormalChemResearch.CoupledCluster.SD.FibreEquation
public import FormalChemResearch.CoupledCluster.SD.LocalGeometryBridge
@[expose] public section


/-! Strict excess and the dimension form of the CCSD classification. -/

noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable (K : Type) [Field K] {d v : ℕ}

variable [CharZero K]

theorem singles_off_positive (hd : 3 ≤ d) (hv : d ≤ v) :
    0 < krullDim (singlesOff K d v ∩ ccsdZeroLocus K d v) := by
  classical
  have hcard : 0 < Fintype.card (Exc d v 2) := by
    rw [card_exc]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hcard
  let f : Var d v → MvPolynomial Unit K := fun i => if i = Sum.inr b then X () else 0
  have h := krullDim_param K f (fun _ => Sum.inr b) (by intro i; simp [f])
  rw [Fintype.card_unit] at h
  rw [ccsd_singles_off_eq_ccd]
  apply lt_of_lt_of_le (show 0 < _ from h.symm ▸ Nat.one_pos)
  apply krullDim_mono
  rintro _ ⟨y,rfl⟩
  refine ⟨fun a => by simp [f],fun z => ?_⟩
  unfold wedge
  apply Finset.sum_eq_zero
  intro a _
  split
  · rename_i ha
    have hne : rest a z ha (show 4=2+2 from rfl) ≠ a := by
      intro he
      have hh : Disjoint a.1.val (rest a z ha (show 4=2+2 from rfl)).1.val := Finset.disjoint_sdiff
      rw [he,disjoint_self] at hh
      have e := a.1.property
      rw [hh] at e
      simp at e
    by_cases e : a = b
    · subst b; simp [f,hne]
    · simp [f,e]
  · rfl

theorem ccsd_strict_excess_outside_four [IsAlgClosed K]
    (hd : 3 ≤ d) (hv : d ≤ v) (h : (d,v) ∉ ciPairs) :
    ccsdVars d v - ccsdEqs d v < krullDim (ccsdZeroLocus K d v) ∧
      ∃ P ∈ (ccsdIdeal K d v).minimalPrimes,
        ccsdVars d v - ccsdEqs d v < krullDim (zeroLocus K P) := by
  have hh := singles_off_lower K d v
  have ht := triples_dominate hd hv h
  have hq := triples_quads_le hd hv
  have hn := singles_off_positive K hd hv
  have he : ccsdVars d v - ccsdEqs d v < krullDim (singlesOff K d v ∩ ccsdZeroLocus K d v) :=
    by omega
  exact ⟨he.trans_le (krullDim_mono Set.inter_subset_right), (ccsd_excess_of_singles_off K he).2⟩

theorem ccsd_krullDim_iff_in_four [IsAlgClosed K] (d v : ℕ) (hd : 3 ≤ d) (hv : d ≤ v) :
    krullDim (ccsdZeroLocus K d v) = ccsdVars d v - ccsdEqs d v ↔ (d,v) ∈ ciPairs := by
  constructor
  · intro he
    by_contra hn
    exact (ccsd_strict_excess_outside_four K hd hv hn).1.ne he.symm
  · intro h
    have he := (ccsd_complete_intersection_iff_in_four K d v hd hv).mpr h
    unfold IsCompleteIntersection at he
    omega

end FormalChemResearch.CCSD
