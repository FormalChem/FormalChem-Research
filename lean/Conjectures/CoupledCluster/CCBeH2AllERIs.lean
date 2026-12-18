import Conjectures.CoupledCluster.CCBeH2MixedERI1
import Conjectures.CoupledCluster.CCBeH2MixedERI2
import Conjectures.CoupledCluster.CCBeH2MixedERI3
import Conjectures.CoupledCluster.CCBeH2MixedERI4
import Conjectures.CoupledCluster.CCBeH2MixedERI5
import Conjectures.CoupledCluster.CCBeH2MixedERI6
import Conjectures.CoupledCluster.CCBeH2MixedERI7
import Conjectures.CoupledCluster.CCBeH2MixedERI8

set_option autoImplicit false

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals

private def indices : List (Fin 138) :=
  indices1 ++ indices2 ++ indices3 ++ indices4 ++ indices5 ++ indices6 ++ indices7 ++ indices8

-- Coverage depends only on the bank representatives and the index lists.
set_option maxHeartbeats 2000000 in
private theorem covers : ∀ i, Bank.hasH (Bank.representative i) = true →
    Bank.onlyH (Bank.representative i) = false → i ∈ indices := by
  decide +kernel

theorem beh2_mixed_checks : Bank.MixedChecks := by
  have checked : ∀ i ∈ indices, Bank.twoCheck i = true := by
    simp only [indices, List.append_assoc, List.forall_mem_append]
    exact ⟨mixed_1, mixed_2, mixed_3, mixed_4, mixed_5, mixed_6, mixed_7, mixed_8⟩
  exact fun i h h' => checked i (covers i h h')

theorem beh2_eri_sound_unconditional {z : ℝ} (hz : z ∈ neighborhood) (i j k l : AO) :
    (Bank.eriEnv i j k l).coeff.length ≤ 8 ∧
    |beh2SAOERI z i j k l - (Bank.eriEnv i j k l).eval z| ≤ 1/10000000 :=
  Bank.eri_sound beh2_mixed_checks hz i j k l

end W4_CoupledCluster.CCBeH2AllERIs
