module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Refinement
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Local

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Six Matrix

theorem lj6_candidate_localization (X : Config 2 6)
    (h : GlobalMinimizer (ljEnergy 2 6) X) (m : mask X = 685) :
    -187165487/20000000 ≤ ljEnergy 2 6 X ∧
    ∃ Z : Points 2 6, congruent X Z ∧ GlobalMinimizer (ljEnergy 2 6) Z ∧ mask Z = 685 ∧
      rigidSlice reference (Z-reference) ∧ frobSq (Z-reference) ≤ (1/20000)^2 := by
  obtain ⟨rx,dx⟩ := candidate_region X h m
  obtain ⟨Z,c,s,b,e⟩ := align_planar X reference (δ:=21/100) (R:=12/100)
    conditioning dx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z := (congruent_globalMinimizer invariant6 c).mp h
  have a := refined_lower Z s b (by simpa only [region,e] using rx)
  have l : 0 ≤ frobSq (Z-reference) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have u := lj6_minimum_upper Z z
  unfold U6 at u
  refine ⟨?_,Z,c,z,?_,s,?_⟩
  · linarith only [l,a,z.2 X h.1]
  · simpa only [mask,edge,e] using m
  · linarith only [a,u]

theorem lj6_candidate_unique (X Y : Config 2 6)
    (hx : GlobalMinimizer (ljEnergy 2 6) X) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (mx : mask X = 685) (my : mask Y = 685) : congruent X Y := by
  obtain ⟨_,U,cu,mu,_,su,bu⟩ := lj6_candidate_localization X hx mx
  obtain ⟨_,V,cv,mv,_,sv,bv⟩ := lj6_candidate_localization Y hy my
  have s : rigidSlice reference (V-U) := by
    rw [show V-U = (V-reference)-(U-reference) by abel]
    constructor
    · intro a
      change (∑ i, ((V-reference) i a - (U-reference) i a)) = 0
      rw [Finset.sum_sub_distrib,sv.1 a,su.1 a,sub_self]
    · rw [transpose_sub,Matrix.sub_mul,transpose_sub,sv.2,su.2]
  have eq := lj6_slice_stationary_unique U V
    (by linarith only [bu]) (by linarith only [bv]) s
    (lj6_global_minimizer_stationary U mu) (lj6_global_minimizer_stationary V mv)
  exact common6 cu (eq.symm ▸ cv)

end
end MorseAnd2DLJ
