import Conjectures.CoupledCluster.CCN2RHFBranchChecks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

theorem checked10 :
    ∀ i : Pair, verify 1 0 i none = true ∧
      ∀ j : Pair, verify 1 0 i (some j) = true := by
  decide +kernel

end
end W4_CoupledCluster.CCN2RHFBranch
