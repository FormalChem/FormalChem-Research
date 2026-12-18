import Conjectures.CoupledCluster.CCN2ContinuousBranchBasis

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 80000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge


theorem basis0 : ∀ (k a : Idx), Row.get (linear 0 k) a = n2LinBasis a 0 k ∧
    |Row.get (linear 0 k) a| ≤ 4 := by decide +kernel

theorem basis1 : ∀ (k a : Idx), Row.get (linear 1 k) a = n2LinBasis a 1 k ∧
    |Row.get (linear 1 k) a| ≤ 4 := by decide +kernel

theorem basis2 : ∀ (k a : Idx), Row.get (linear 2 k) a = n2LinBasis a 2 k ∧
    |Row.get (linear 2 k) a| ≤ 4 := by decide +kernel

theorem basis3 : ∀ (k a : Idx), Row.get (linear 3 k) a = n2LinBasis a 3 k ∧
    |Row.get (linear 3 k) a| ≤ 4 := by decide +kernel

theorem basis4 : ∀ (k a : Idx), Row.get (linear 4 k) a = n2LinBasis a 4 k ∧
    |Row.get (linear 4 k) a| ≤ 4 := by decide +kernel

theorem basis5 : ∀ (k a : Idx), Row.get (linear 5 k) a = n2LinBasis a 5 k ∧
    |Row.get (linear 5 k) a| ≤ 4 := by decide +kernel

theorem basis6 : ∀ (k a : Idx), Row.get (linear 6 k) a = n2LinBasis a 6 k ∧
    |Row.get (linear 6 k) a| ≤ 4 := by decide +kernel

theorem basis7 : ∀ (k a : Idx), Row.get (linear 7 k) a = n2LinBasis a 7 k ∧
    |Row.get (linear 7 k) a| ≤ 4 := by decide +kernel

theorem basis8 : ∀ (k a : Idx), Row.get (linear 8 k) a = n2LinBasis a 8 k ∧
    |Row.get (linear 8 k) a| ≤ 4 := by decide +kernel

theorem basis9 : ∀ (k a : Idx), Row.get (linear 9 k) a = n2LinBasis a 9 k ∧
    |Row.get (linear 9 k) a| ≤ 4 := by decide +kernel

theorem basis10 : ∀ (k a : Idx), Row.get (linear 10 k) a = n2LinBasis a 10 k ∧
    |Row.get (linear 10 k) a| ≤ 4 := by decide +kernel

theorem basis11 : ∀ (k a : Idx), Row.get (linear 11 k) a = n2LinBasis a 11 k ∧
    |Row.get (linear 11 k) a| ≤ 4 := by decide +kernel

theorem basis12 : ∀ (k a : Idx), Row.get (linear 12 k) a = n2LinBasis a 12 k ∧
    |Row.get (linear 12 k) a| ≤ 4 := by decide +kernel

theorem basis13 : ∀ (k a : Idx), Row.get (linear 13 k) a = n2LinBasis a 13 k ∧
    |Row.get (linear 13 k) a| ≤ 4 := by decide +kernel

theorem basis14 : ∀ (k a : Idx), Row.get (linear 14 k) a = n2LinBasis a 14 k ∧
    |Row.get (linear 14 k) a| ≤ 4 := by decide +kernel

theorem basis15 : ∀ (k a : Idx), Row.get (linear 15 k) a = n2LinBasis a 15 k ∧
    |Row.get (linear 15 k) a| ≤ 4 := by decide +kernel

theorem basis16 : ∀ (k a : Idx), Row.get (linear 16 k) a = n2LinBasis a 16 k ∧
    |Row.get (linear 16 k) a| ≤ 4 := by decide +kernel

end W4_CoupledCluster.CCN2ContinuousBranch
