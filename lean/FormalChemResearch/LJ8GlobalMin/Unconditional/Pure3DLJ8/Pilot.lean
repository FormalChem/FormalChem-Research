module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.MaskBridge
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tree0
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tree1
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tree4221397
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tree26029
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tree398
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Candidate

@[expose] public section
set_option warningAsError false

/-! The three v2 non-candidate trees use 1, 2 and 158 leaves, respectively.
Two additional sparse graphs use the direct moment and slab estimates.
The separate candidate result is `Replay.candidate_exterior_123`.

Certificate data adapted from the CC BY 4.0 v2 archive accompanying
*Exact Global Optimality and Uniqueness of the Eight-Particle
Three-Dimensional Lennard–Jones Cluster*, doi:10.5281/zenodo.25106407.
The integer certificates retain selected dual directions and inequalities.
Nonnegative weights, scalar supports and the final residual bound are
checked afresh. No file access is needed to check the proofs. -/

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ8

theorem pilot_exclusions (X : Config 8) (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ U8) (m : ℕ) (hm : m ∈ [4221397,26029,398,0,1]) :
    ¬ HasMask X m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact Replay.exclude_mask4221397 X hf hs he
  · exact Replay.exclude_mask26029 X hf hs he
  · exact Replay.exclude_mask398 X hf hs he
  · exact exclude_mask0 X hf hs he
  · exact exclude_mask1 X hf hs he

theorem minimizer_pilot_exclusions {X : Config 8} (hm : Minimizer X)
    (σ : Equiv.Perm (Fin 8)) (m : ℕ) (h : m ∈ [4221397,26029,398,0,1]) :
    ¬ HasMask (X ∘ σ) m := by
  have he : ljEnergy X ≤ U8 :=
    (hm.2 LJ8UpperAndSeparation.csConfig LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.1).trans
      LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound.2.le
  exact pilot_exclusions (X ∘ σ) (fun i j ne => hm.1 (σ i) (σ j) (σ.injective.ne ne))
    ((stationary_of_minimizer hm).perm σ) ((Pure3DLJ6.energy_perm X σ).le.trans he) m h

end Pure3DLJ8
