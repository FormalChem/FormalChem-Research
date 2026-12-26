module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Procrustes
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Pilot

@[expose] public section
set_option warningAsError false

/-! Unconditional compactness and stationary separation for the three-dimensional
eight-particle Lennard–Jones energy, with pilot graph exclusions. -/

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ8

theorem lj8_minimizer_bounds {X : Config 8} (hm : Minimizer X) :
    ljEnergy X ≤ U8 ∧
    (∀ i j, i ≠ j → (9013/10000 : ℝ)^2 < sqDist X i j) ∧
    (∀ i j, sqDist X i j < (24827/10000 : ℝ)^2) ∧
    (LJ8RigidityUniqueness.weakEdges X).card ≤ 10 ∧
    LJ8RigidityUniqueness.passesIncidentFilters X := by
  have he : ljEnergy X ≤ U8 :=
    (hm.2 LJ8UpperAndSeparation.csConfig LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.1).trans
      LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.2.le
  obtain ⟨hs,hw,hf⟩ := lj8_minimizer_filters X hm
  exact ⟨he,hs,lj8_sublevel_diameter_bound X hm.1 he,hw,hf⟩

end Pure3DLJ8
