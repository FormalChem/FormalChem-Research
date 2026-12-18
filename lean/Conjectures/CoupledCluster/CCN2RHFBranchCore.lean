import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed
noncomputable section

def hW (s : SubInt) (i j : AO) := coreW s (min i j) (max i j)

private def checkCore (s : SubInt) (i j : AO) :=
  (hW s i j).check (FastTM.toTM (FastTM.fastCore s i j))

private theorem coreL : ∀ i j, i ≤ j → checkCore 0 i j = true := by decide +kernel
private theorem coreR : ∀ i j, i ≤ j → checkCore 1 i j = true := by decide +kernel

private theorem coreUpper {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s)
    {i j : AO} (h : i ≤ j) :
    (hW s i j).model.Mem (coordSub s R) (n2SAOCoreH R i j) := by
  have hc : checkCore s i j = true := by
    fin_cases s
    · exact coreL i j h
    · exact coreR i j h
  have ho : (FastTM.fastCore s i j).ok = true := by
    simp only [checkCore, Witness.check, N2TM.forceTM_eq, TM.tighten, TM.sub, TM.add,
      FastTM.toTM, Bool.and_eq_true_iff] at hc
    exact hc.1.1.1
  unfold checkCore at hc
  rw [FastTM.fastCore_matches s i j ho] at hc
  exact Witness.sound (coordSub_bound hR) ((Sym.coreF i j).valid s hR) hc

theorem coreMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j : AO) :
    (hW s i j).model.Mem (coordSub s R) (n2SAOCoreH R i j) := by
  rcases le_total i j with h | h
  · exact coreUpper hR h
  rw [n2SAOCoreH_symm, show hW s i j = hW s j i by simp only [hW,min_comm i j,max_comm i j]]
  exact coreUpper hR h

end
end W4_CoupledCluster.CCN2RHFBranch
