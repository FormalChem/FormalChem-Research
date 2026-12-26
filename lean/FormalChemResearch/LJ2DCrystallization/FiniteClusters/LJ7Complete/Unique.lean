module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Local

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Seven Matrix

theorem lj7_candidate_unique (X Y : Config 2 7)
    (hx : GlobalMinimizer (ljEnergy 2 7) X) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (mx : mask X = 43868) (my : mask Y = 43868) : congruent X Y := by
  obtain ⟨U,cu,mu,su,bu⟩ := lj7_candidate_localization X hx mx
  obtain ⟨V,cv,mv,sv,bv⟩ := lj7_candidate_localization Y hy my
  have s : rigidSlice reference (V-U) := by
    rw [show V-U = (V-reference)-(U-reference) by abel]
    constructor
    · intro a
      change (∑ i, ((V-reference) i a - (U-reference) i a)) = 0
      rw [Finset.sum_sub_distrib,sv.1 a,su.1 a,sub_self]
    · rw [transpose_sub,Matrix.sub_mul,transpose_sub,sv.2,su.2]
  have eq := lj7_slice_stationary_unique U V
    (by linarith only [bu]) (by linarith only [bv]) s
    (lj7_global_minimizer_stationary U mu) (lj7_global_minimizer_stationary V mv)
  exact common7 cu (eq.symm ▸ cv)

end
end MorseAnd2DLJ
