module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment0
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment1
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment2
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment3
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment4
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment5
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment6
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment7
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment8
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Augment9
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Complete
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Nodup

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8
noncomputable section
open Census
set_option maxHeartbeats 3000000

theorem steps (n : ℕ) (hn : n < 10) : Step (level n) (level (n+1)) 0 (level n).size := by
  interval_cases n
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9

theorem rep_lt {m : ℕ} (h : m ∈ representatives) : m < 2^28 := by
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  exact Nat.mod_lt _ (by decide)

theorem nonCandidateMasks_lt {m : ℕ} (h : m ∈ nonCandidateMasks) : m < 2^28 := by
  rw [← survivors] at h
  exact rep_lt (List.mem_filter.mp h).1

theorem nonCandidateMasks_hasMask {X : Config 8} {m : ℕ} (h : m ∈ nonCandidateMasks) :
    weakMask X = m ↔ HasMask X m := weakMask_eq_iff (nonCandidateMasks_lt h)

/-- Complete coverage of the sublevel, including nonstationary points. -/
theorem lj8_sublevel_census (X : Config 8) (hf : CollisionFree X) (he : ljEnergy X ≤ U8) :
    ∃ σ : Equiv.Perm (Fin 8), weakMask (LJ8RigidityUniqueness.relabel σ X) = 153240326 ∨
      weakMask (LJ8RigidityUniqueness.relabel σ X) ∈ nonCandidateMasks := by
  have bound := lj8_at_most_ten_weak_edges X he
  obtain ⟨σ,m,hmem,hr⟩ := complete steps (weakEdges X)
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2) bound
  have hm := weak_has hr
  by_cases hc : m = 304679
  · subst m
    obtain ⟨τ,ht⟩ := candidate_change hm
    exact ⟨τ.trans σ,Or.inl ht⟩
  have hrep : m ∈ representatives :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le bound),hmem⟩
  have hel := eligible_of_sublevel (fun i j ne => hf (σ i) (σ j) (σ.injective.ne ne))
    ((Pure3DLJ6.energy_perm X σ).le.trans he) hm
  refine ⟨σ,Or.inr ?_⟩
  change weakMask (X ∘ σ) ∈ nonCandidateMasks
  rw [(weakMask_eq_iff (rep_lt hrep)).mpr hm,← survivors]
  exact List.mem_filter.mpr ⟨hrep,by simp [hel,hc]⟩

end
end Pure3DLJ8
