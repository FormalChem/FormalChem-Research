import Conjectures.CoupledCluster.Stage10Closure.CCDProjection
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412NullconeClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false

open W4_CoupledCluster.CCResolventDegree W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCGeneralCCDBreakdown W4_CoupledCluster.CCZ412NullconeClassification
open W4_CoupledCluster.CCZ412CoordBridge hiding ccdZeroLocus
open W4_CoupledCluster.Stage10Closure

namespace W4_CoupledCluster.CCGeneralClassificationComplete

theorem z412_complete_intersection_krullDim :
    krullDim 168 (ccdZeroLocus 4 8) = 98 :=
  z412_dimension_transport.trans z412_complete_intersection_unconditional.2.2

theorem z411_complete_intersection_fully_unconditional :
    krullDim 126 (ccdZeroLocus 4 7) = 91 := by
  apply le_antisymm _ (ccdZeroLocus_krullDim_ge_expected 4 7)
  change krullDim 126 (ccdZeroLocus 4 7) ≤ 91
  have h := z411_projection_bound
  rw [z412_complete_intersection_krullDim] at h
  omega

theorem z411_dimension_and_segre_sum :
    krullDim 126 (ccdZeroLocus 4 7) = 91 ∧
    (∑ k ∈ Finset.range 127, fultonDelta (completeIntersectionSegre 35) k) = 93 * 2^35 - 1 ∧
    93 * 2^35 - 1 = (3195455668223 : ℤ) :=
  ⟨z411_complete_intersection_fully_unconditional, z411_exact_ccdeg, by decide⟩

theorem ccd_complete_intersection_iff_in_six (d v : ℕ) (hd : 4 ≤ d) (hdv : d ≤ v) :
    krullDim (ccdVars d v) (ccdZeroLocus d v) = ccdVars d v - ccdQuads d v ↔
      (d, v) ∈ ciPairsOrdered := by
  constructor
  · intro h
    by_contra hn
    exact (ccd_not_complete_intersection_outside_six hd hdv hn).ne h.symm
  · intro h
    simp only [ciPairsOrdered, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact z48_complete_intersection_krullDim
    · exact z49_complete_intersection_krullDim
    · exact z410_complete_intersection_krullDim
    · exact z411_complete_intersection_fully_unconditional
    · exact z412_complete_intersection_krullDim
    · exact z510_complete_intersection_krullDim

end W4_CoupledCluster.CCGeneralClassificationComplete
