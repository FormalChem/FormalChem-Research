module

public import FormalChemResearch.CoupledCluster.SD.SmallThree
public import FormalChemResearch.CoupledCluster.SD.Quadric

@[expose] public section


noncomputable section
open Module

namespace FormalChemResearch.CCSD
open Four

def stratumBound4 (r : ℕ) : ℕ := r*4 + (4-r)*r + (19 + dualBound r)

theorem ranks44 : List.map stratumBound4 (List.range 5) = [35,33,34,34,35] := by decide

theorem top_ranks44 (r : ℕ) (hr : r ≤ 4) :
    stratumBound4 r = 35 ↔ r = 0 ∨ r = 4 := by interval_cases r <;> decide

variable (K : Type) [Field K] [CharZero K]

theorem generic_44_bound {F : Type} [Field F] [Algebra K F]
    (x : Var 4 4 → F) (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hp : ∀ p ∈ ccsdIdeal K 4 4, MvPolynomial.aeval x p = 0) :
    Algebra.trdeg K F ≤ (stratumBound4 (singleMatrix (x ∘ Sum.inl)).rank : Cardinal) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let s := x ∘ Sum.inl
  let L := IntermediateField.adjoin K (Set.range s)
  obtain ⟨hS,hY,hfull⟩ := trdeg_ccsd hx hp
  obtain ⟨A,U,hq⟩ := quartic_relation hp
  have hlt : Algebra.trdeg L F < (finrank F (multiplySingle s).ker : Cardinal) :=
    lt_of_le_of_ne hY (fun h => quad_not_on_kernel A U s (hfull h _ hq))
  have hK : Algebra.trdeg L F ≤ ((19 + dualBound (singleMatrix s).rank : ℕ) : Cardinal) := by
    rw [← Order.lt_succ_iff, Cardinal.succ_natCast, ← Nat.cast_succ]
    apply lt_of_lt_of_le hlt
    have hb := kernel_bound s
    exact_mod_cast (by omega : finrank F (multiplySingle s).ker ≤
      (19 + dualBound (singleMatrix s).rank).succ)
  rw [← trdeg_add_eq K L, stratumBound4, Nat.cast_add]
  exact add_le_add hS hK

theorem ccsd_44_upper : krullDim (ccsdZeroLocus K 4 4) ≤ 35 := by
  apply krull_upper_of_generic
  intro F _ _ x hx hp
  let s := x ∘ Sum.inl
  have hr : (singleMatrix s).rank ≤ 4 := by
    simpa [Occ, Fintype.card_finset_len] using (singleMatrix s).rank_le_card_height
  have h : stratumBound4 (singleMatrix s).rank ≤ 35 := by
    generalize (singleMatrix s).rank = r at *
    interval_cases r <;> decide
  exact (generic_44_bound K x hx hp).trans (by exact_mod_cast h)

variable [IsAlgClosed K]

theorem ccsd_44_dimension : krullDim (ccsdZeroLocus K 4 4) = 35 := by
  have h := ccsd_krull_lower K 4 4
  rw [show ccsdEqs 4 4 = 17 by decide, show ccsdVars 4 4 = 52 by decide] at h
  exact le_antisymm (ccsd_44_upper K) (by omega)

theorem ccsd_44_complete_intersection : IsCompleteIntersection (ccsdZeroLocus K 4 4) := by
  rw [IsCompleteIntersection, ccsd_44_dimension]; decide

theorem ccsd_complete_intersection_iff_in_four (d v : ℕ) (hd : 3 ≤ d) (hdv : d ≤ v) :
    IsCompleteIntersection (ccsdZeroLocus K d v) ↔
      (d, v) ∈ ({(3,3), (3,4), (3,5), (4,4)} : Finset (ℕ × ℕ)) := by
  constructor
  · exact fun h => Classical.byContradiction fun hn => ccsd_not_ci_outside_four K hd hdv hn h
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ccsd_33_complete_intersection K
    · exact ccsd_34_complete_intersection K
    · exact ccsd_35_complete_intersection K
    · exact ccsd_44_complete_intersection K

end FormalChemResearch.CCSD
