import Conjectures.CoupledCluster.CCN2ContinuousBranchLinear0
import Conjectures.CoupledCluster.CCN2ContinuousBranchLinear1
import Conjectures.CoupledCluster.CCN2ContinuousBranchLinear2


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 80000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

theorem lin_ok : ∀ i k a, Row.get (linear i k) a = n2LinBasis a i k ∧
    |Row.get (linear i k) a| ≤ 4 := by
  intro i
  fin_cases i
  · exact basis0
  · exact basis1
  · exact basis2
  · exact basis3
  · exact basis4
  · exact basis5
  · exact basis6
  · exact basis7
  · exact basis8
  · exact basis9
  · exact basis10
  · exact basis11
  · exact basis12
  · exact basis13
  · exact basis14
  · exact basis15
  · exact basis16
  · exact basis17
  · exact basis18
  · exact basis19
  · exact basis20
  · exact basis21
  · exact basis22
  · exact basis23
  · exact basis24
  · exact basis25
  · exact basis26
  · exact basis27
  · exact basis28
  · exact basis29
  · exact basis30
  · exact basis31
  · exact basis32
  · exact basis33
  · exact basis34
  · exact basis35
  · exact basis36
  · exact basis37
  · exact basis38
  · exact basis39
  · exact basis40
  · exact basis41
  · exact basis42
  · exact basis43
  · exact basis44
  · exact basis45
  · exact basis46
  · exact basis47
  · exact basis48
  · exact basis49
  · exact basis50

def Couplings (i : Idx) : Prop :=
  ∀ k a, Row.get (connect i k) a = CCN2ActiveBridge.coupling (n2BasisQuadG_Z a) i k ∧
    |Row.get (connect i k) a| ≤ 1

instance (i : Idx) : Decidable (Couplings i) := by unfold Couplings; infer_instance

private theorem first : ∀ i : Idx, i.val < 17 → Couplings i := by decide +kernel
private theorem middle : ∀ i : Idx, 17 ≤ i.val → i.val < 34 → Couplings i := by decide +kernel
private theorem last : ∀ i : Idx, 34 ≤ i.val → Couplings i := by decide +kernel

theorem coupling_ok (i : Idx) : Couplings i := by
  by_cases h : i.val < 17
  · exact first i h
  by_cases g : i.val < 34
  · exact middle i (by omega) g
  exact last i (by omega)

theorem source_ok : ∀ i a, Row.get (source i) a = n2ConstBasis a i ∧
    |Row.get (source i) a| ≤ 1 := by decide +kernel

end W4_CoupledCluster.CCN2ContinuousBranch
