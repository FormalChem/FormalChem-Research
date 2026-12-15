import Conjectures.CoupledCluster.CCN2ContinuousBranchGeometry
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks3
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks6
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks9
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks12
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks15
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks18
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks21
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks24
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks27
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks30
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks33
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks36
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks39
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks42
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks45
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks48
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks51
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks54
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks57
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks60
import Conjectures.CoupledCluster.CCN2ContinuousBranchChecks63

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

theorem patch_certified (i : Patch) :
    (certificate i).Algebra ∧ (certificate i).Bounds (model i) 1400000 := by
  fin_cases i
  · exact ⟨algebra0,bounds0⟩
  · exact ⟨algebra1,bounds1⟩
  · exact ⟨algebra2,bounds2⟩
  · exact ⟨algebra3,bounds3⟩
  · exact ⟨algebra4,bounds4⟩
  · exact ⟨algebra5,bounds5⟩
  · exact ⟨algebra6,bounds6⟩
  · exact ⟨algebra7,bounds7⟩
  · exact ⟨algebra8,bounds8⟩
  · exact ⟨algebra9,bounds9⟩
  · exact ⟨algebra10,bounds10⟩
  · exact ⟨algebra11,bounds11⟩
  · exact ⟨algebra12,bounds12⟩
  · exact ⟨algebra13,bounds13⟩
  · exact ⟨algebra14,bounds14⟩
  · exact ⟨algebra15,bounds15⟩
  · exact ⟨algebra16,bounds16⟩
  · exact ⟨algebra17,bounds17⟩
  · exact ⟨algebra18,bounds18⟩
  · exact ⟨algebra19,bounds19⟩

end W4_CoupledCluster.CCN2ContinuousBranch
