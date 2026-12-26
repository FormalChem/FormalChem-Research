module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.TreeReplay

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8SparseGraphExclusion
namespace Pure3DLJ8

/-- The single leaf of mask zero follows from the rank-three moment inequality. -/
theorem exclude_mask0 (X : Config 8) (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ U8) (hm : HasMask X 0) : False := by
  have strong (i j : Fin 8) (ne : i ≠ j) : ¬ Weak X i j := by
    rw [hm i j ne]; simp
  have sep := sparse_separation hs hf he (fun _ _ _ _ _ _ kj _ _ hk _ => strong _ _ kj.symm hk)
  have h := lj8_zero_weak_a_minus_excluded X (fun p hp => by
    have ne := (Finset.mem_filter.mp hp).2.ne
    exact strong_box sep ne (strong _ _ ne))
  exact h.not_ge (by simpa [witnessUpper,U8] using he)

end Pure3DLJ8
