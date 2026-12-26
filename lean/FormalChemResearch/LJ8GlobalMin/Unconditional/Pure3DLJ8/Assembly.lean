module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.CandidateFull
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Frechet

@[expose] public section
set_option warningAsError false

/-! Final assembly. All geometric, localization and candidate arguments are
internal. The remaining input is exactly the exclusion on the 1055 masks. -/

open LJ8SoundnessKernel LJ8RigidityUniqueness
open GeneralRigidityUniqueness (GlobalMinimizer)
namespace Pure3DLJ8
noncomputable section

theorem lj8_candidate_exterior {X : Config 8} (hf : CollisionFree X)
    (hs : Stationary X) (he : ljEnergy X ≤ U8) (hm : weakMask X = 153240326) :
    referenceError X V2.ref < V2.cutoff :=
  Replay.Candidate.candidate_inside X hf hs he ((weakMask_eq_iff (by decide)).mp hm)

theorem lj8_candidate_unique {Y : Config 8} (hy : Certified Y)
    {X : Config 8} (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ ljEnergy Y) (hm : weakMask X = 153240326) : congruent X Y :=
  hy.glue X (Equiv.refl _) (lj8_candidate_exterior hf hs (he.trans hy.upper) hm).le he

theorem lj8_candidate_minimizer {Y : Config 8} (hy : Certified Y)
    {X : Config 8} (hx : globalMinimizer X) (hm : weakMask X = 153240326) :
    congruent X Y :=
  lj8_candidate_unique hy hx.1 (stationary_of_minimizer hx) (hx.2 _ hy.free) hm

/-- Accept exclusions stated directly in the interface of the tree verifier. -/
theorem nonCandidate_of_hasMask
    (trees : ∀ m ∈ nonCandidateMasks, ∀ X : Config 8,
      CollisionFree X → Stationary X → ljEnergy X ≤ U8 → ¬ HasMask X m) :
    ∀ m ∈ nonCandidateMasks, ∀ X : Config 8,
      CollisionFree X → Stationary X → ljEnergy X ≤ U8 → weakMask X = m → False :=
  fun m h X hf hs he hm => trees m h X hf hs he ((nonCandidateMasks_hasMask h).mp hm)

/-- The same interface for callers using the Fréchet definition. -/
theorem nonCandidate_of_frechet
    (trees : ∀ m ∈ nonCandidateMasks, ∀ X : Config 8,
      CollisionFree X →
      GeneralRigidityUniqueness.Stationary (LJ2DSeparationAndWitness.ljEnergy 3 8) X →
      ljEnergy X ≤ U8 → weakMask X = m → False) :
    ∀ m ∈ nonCandidateMasks, ∀ X : Config 8,
      CollisionFree X → Stationary X → ljEnergy X ≤ U8 → weakMask X = m → False :=
  fun m h X hf hs => trees m h X hf ((stationary_iff_frechet hf).mp hs)

theorem lj8_global_optimality_and_uniqueness_of_non_candidate
    (hNonCand : ∀ m ∈ nonCandidateMasks, ∀ X : Config 8,
      CollisionFree X → Stationary X → ljEnergy X ≤ U8 →
      weakMask X = m → False) :
    ∃ Y : Config 8, CollisionFree Y ∧
      GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) Y ∧
      (∀ X : Config 8, GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) X ↔
        congruent X Y) ∧
      exactEnergyLower ≤ ljEnergy Y ∧ ljEnergy Y ≤ exactEnergyUpper := by
  obtain ⟨Y,hY⟩ := lj8_rigidity
  have all (X : Config 8) (hx : globalMinimizer X) : congruent X Y := by
    have he := hx.2 Y hY.free
    have hu := he.trans hY.upper
    obtain ⟨σ,hσ⟩ := lj8_sublevel_census X hx.1 hu
    have hf : CollisionFree (X ∘ σ) :=
      fun i j ne => hx.1 _ _ (σ.injective.ne ne)
    have hs := (stationary_of_minimizer hx).perm σ
    have hw := (Pure3DLJ6.energy_perm X σ).le.trans hu
    rcases hσ with hc|hn
    · exact hY.glue X σ (lj8_candidate_exterior hf hs hw hc).le he
    · exact (hNonCand _ hn (X ∘ σ) hf hs hw rfl).elim
  obtain ⟨Z,hZ,_⟩ := attainment
  have hZY := (congruent_invariants (all Z hZ)).1
  have hmin : globalMinimizer Y := ⟨hY.free,fun W hw => hZY.symm.trans_le (hZ.2 W hw)⟩
  refine ⟨Y,hY.free,hmin,fun X => ⟨all X,fun h => ?_⟩,hY.energy⟩
  obtain ⟨he,hf⟩ := congruent_invariants h
  exact ⟨hf.mpr hY.free,fun W hw => he.trans_le (hmin.2 W hw)⟩

end
end Pure3DLJ8
