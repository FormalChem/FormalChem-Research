import Conjectures.CoupledCluster.CCBeH2RHFCoreRadii

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise
open CCBeH2Integrals CCBeH2Integrals.Sym

def coreRows2 : List (AO × AO) := [(1,1), (1,2), (1,3), (2,2), (2,3)]

theorem checkedCore2 : ∀ p ∈ coreRows2, coreVerified p := by
  apply verifyCore
  decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
