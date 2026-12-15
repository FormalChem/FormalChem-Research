import Conjectures.CoupledCluster.CCN2RHFBranchChecks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

private theorem atCenter : ∀ i : Pair, verify 0 1 i none = true := by decide +kernel
private theorem firstAxis : ∀ i : Pair, verify 0 1 i (some 0) = true := by decide +kernel
private theorem secondAxis : ∀ i : Pair, verify 0 1 i (some 1) = true := by decide +kernel

theorem checked01 :
    ∀ i : Pair, verify 0 1 i none = true ∧
      ∀ j : Pair, verify 0 1 i (some j) = true := by
  intro i
  refine ⟨atCenter i, ?_⟩
  intro j
  fin_cases j
  · exact firstAxis i
  · exact secondAxis i

end
end W4_CoupledCluster.CCN2RHFBranch
