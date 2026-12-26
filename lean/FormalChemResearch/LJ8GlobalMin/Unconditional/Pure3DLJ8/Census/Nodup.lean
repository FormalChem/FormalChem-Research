module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Filters

@[expose] public section
set_option warningAsError false

namespace Pure3DLJ8
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def key (m : ℕ) : ℕ :=
  (List.range 28).countP (fun k => m.testBit k) * 2^28 + m

theorem nonCandidateMasks_nodup : nonCandidateMasks.Nodup := by
  have h : (nonCandidateMasks.map key).IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).nodup.of_map _

theorem nonCandidateMasks_omit_candidate :
    304679 ∉ nonCandidateMasks ∧ 153240326 ∉ nonCandidateMasks := by decide +kernel

end
end Pure3DLJ8
