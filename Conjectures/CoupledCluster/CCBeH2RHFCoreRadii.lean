import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise
open CCBeH2Integrals CCBeH2Integrals.Sym

-- The contraction of two hydrogen sites incurs extra rounding, including
-- for the mixed Be-H entries. Budgets here are in units of 10⁻¹².
def coreBudget (i j : AO) :=
  coreLimit i j + if hydrogen i || hydrogen j then 22 else 0

abbrev coreVerified (p : AO × AO) :=
  radius (Bank.coreEnv p.1 p.2) (core p.1 p.2).tm ≤ limit (coreBudget p.1 p.2)

noncomputable def coreOK (p : AO × AO) := decide
  (radius (Bank.coreEnv p.1 p.2) (core p.1 p.2).tm ≤ limit (coreBudget p.1 p.2))

theorem verifyCore {l : List (AO × AO)} (h : ∀ p ∈ l, coreOK p = true) :
    ∀ p ∈ l, coreVerified p := fun p hp => of_decide_eq_true (h p hp)

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
