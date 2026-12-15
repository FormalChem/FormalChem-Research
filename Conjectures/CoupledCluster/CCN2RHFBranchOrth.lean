import Conjectures.CoupledCluster.CCN2RHFBranchOrth0
import Conjectures.CoupledCluster.CCN2RHFBranchOrth1
import Conjectures.CoupledCluster.CCN2RHFBranchOrth2
import Conjectures.CoupledCluster.CCN2RHFBranchOrth3
import Conjectures.CoupledCluster.CCN2RHFBranchOrth4
import Conjectures.CoupledCluster.CCN2RHFBranchOrth5
import Conjectures.CoupledCluster.CCN2RHFBranchOrth6
import Conjectures.CoupledCluster.CCN2RHFBranchOrth7
import Conjectures.CoupledCluster.CCN2RHFBranchOrth8
import Conjectures.CoupledCluster.CCN2RHFBranchOrth9
import Conjectures.CoupledCluster.CCN2RHFBranchOrth10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

set_option synthInstance.maxSize 4096 in
private theorem covered : ∀ k : Fin 292,
    k ∈ quartets0 ∨ k ∈ quartets1 ∨ k ∈ quartets2 ∨ k ∈ quartets3 ∨ k ∈ quartets4 ∨ k ∈ quartets5 ∨ k ∈ quartets6 ∨ k ∈ quartets7 ∨ k ∈ quartets8 ∨ k ∈ quartets9 ∨ k ∈ quartets10 := by decide +kernel

theorem orthChecked (s : SubInt) (k : Fin 292) : orthCheck s k = true := by
  rcases covered k with h | h | h | h | h | h | h | h | h | h | h
  · exact List.all_eq_true.mp (quartets0_ok s) k h
  · exact List.all_eq_true.mp (quartets1_ok s) k h
  · exact List.all_eq_true.mp (quartets2_ok s) k h
  · exact List.all_eq_true.mp (quartets3_ok s) k h
  · exact List.all_eq_true.mp (quartets4_ok s) k h
  · exact List.all_eq_true.mp (quartets5_ok s) k h
  · exact List.all_eq_true.mp (quartets6_ok s) k h
  · exact List.all_eq_true.mp (quartets7_ok s) k h
  · exact List.all_eq_true.mp (quartets8_ok s) k h
  · exact List.all_eq_true.mp (quartets9_ok s) k h
  · exact List.all_eq_true.mp (quartets10_ok s) k h

end
end W4_CoupledCluster.CCN2RHFBranch
