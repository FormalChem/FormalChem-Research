import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesH0
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesH1
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesG0
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesG1
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesG2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

theorem hChecked (s : SubInt) : ∀ p, checkH s p = true := by
  fin_cases s
  · exact hChecked0
  · exact hChecked1

private theorem coveredG : ∀ k : Fin 45,
    k ∈ keys0 ∨ k ∈ keys5 ∨ k ∈ keys10 ∨ k ∈ keys15 ∨ k ∈ keys20 ∨ k ∈ keys25 ∨ k ∈ keys30 ∨ k ∈ keys35 ∨ k ∈ keys40 := by decide +kernel

theorem gChecked (s : SubInt) (k : Fin 45) : checkG s k = true := by
  rcases coveredG k with h|h|h|h|h|h|h|h|h
  · exact List.all_eq_true.mp (keys0_ok s) k h
  · exact List.all_eq_true.mp (keys5_ok s) k h
  · exact List.all_eq_true.mp (keys10_ok s) k h
  · exact List.all_eq_true.mp (keys15_ok s) k h
  · exact List.all_eq_true.mp (keys20_ok s) k h
  · exact List.all_eq_true.mp (keys25_ok s) k h
  · exact List.all_eq_true.mp (keys30_ok s) k h
  · exact List.all_eq_true.mp (keys35_ok s) k h
  · exact List.all_eq_true.mp (keys40_ok s) k h

end
end W4_CoupledCluster.CCN2RHFBranch
