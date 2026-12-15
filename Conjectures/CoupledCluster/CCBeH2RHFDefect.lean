import Conjectures.CoupledCluster.CCBeH2RHFJacobian
import Conjectures.CoupledCluster.CCBeH2RHFJacobian1
import Conjectures.CoupledCluster.CCBeH2RHFJacobian2
import Conjectures.CoupledCluster.CCBeH2RHFJacobian3
import Conjectures.CoupledCluster.CCBeH2RHFJacobian4
import Conjectures.CoupledCluster.CCBeH2RHFJacobian5
import Conjectures.CoupledCluster.CCBeH2RHFJacobian6
import Conjectures.CoupledCluster.CCBeH2RHFJacobian7
import Conjectures.CoupledCluster.CCBeH2RHFPatch1
import Conjectures.CoupledCluster.CCBeH2RHFPatch2
import Conjectures.CoupledCluster.CCBeH2RHFPatch3
import Conjectures.CoupledCluster.CCBeH2RHFPatch4

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise
open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm
open Matrix Metric
open scoped Matrix.Norms.Elementwise

noncomputable section

private theorem checked (a b : AO) : jacOK a b = true := by
  fin_cases b
  · exact column1 a
  · exact column2 a
  · exact column3 a
  · exact column4 a
  · exact column5 a
  · exact column6 a
  · exact column7 a

private theorem patches (m : Fin 8) : patchOK m := by
  fin_cases m
  · exact patchPair1.1
  · exact patchPair1.2
  · exact patchPair2.1
  · exact patchPair2.2
  · exact patchPair3.1
  · exact patchPair3.2
  · exact patchPair4.1
  · exact patchPair4.2

private theorem approx_mem (hm : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood)
    {κ : V} (hk : κ ∈ closedBall 0 outerRadius) (a b : AO) :
    (approxJac a b).Mem (coord z) (jacobian z κ a b) := by
  have hc := checked a b
  simp only [jacOK,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  have h := TM.rad_bound (coord_bound hz)
    (TM.mem_sub (jac_mem hz hk hm a b) (TM.mem_row _ (jacRows a b))) hc.1
  rw [sub_mul,div_mul_cancel₀ _ (by norm_num [D])] at h
  intro _
  exact ⟨_,TM.rep_row _ _,h.trans (Int.cast_le.mpr hc.2)⟩

private theorem by_columns (L : Op) : matCLM (fun i j => L (direction j) i) = L := by
  let M : Mat := fun i j => L (direction j) i
  have he (j : AO) : matCLM M (direction j) = L (direction j) := by
    ext i
    change (M *ᵥ (direction j).ofLp) i = _
    simp [mulVec,dotProduct,direction,M]
  change matCLM M = L
  apply ContinuousLinearMap.ext
  intro v
  rw [← (EuclideanSpace.basisFun AO ℝ).sum_repr v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,EuclideanSpace.basisFun_apply]
  rw [show EuclideanSpace.single j (1:ℝ) = direction j from rfl, he]

theorem defect_le (hm : Bank.MixedChecks) (m : Fin 8) {z : ℝ} (hz : z ∈ rhfPatch m)
    {κ : V} (hk : κ ∈ closedBall 0 outerRadius) :
    ‖defect z (matCLM (pre m)) κ‖ ≤ 1/4 := by
  let L := defect z (matCLM (pre m)) κ
  let M : Mat := fun i j => L (direction j) i
  have hb (i j : AO) : |M i j * D| ≤ (entryBound m i j:ℝ) := by
    apply entry_bound m (patches m) hz
    rw [remainder,Series.memo_eq,id]
    have hmij : M i j = direction j i - matCLM (pre m)
        (fderiv ℝ (beh2RHFResidual z) κ (direction j)) i := rfl
    rw [hmij]
    apply TM.mem_sub
    · rw [show direction j i = if i = j then 1 else 0 by simp [direction]]
      split
      · exact one_mem _
      · exact zero_mem _
    · exact total_mem fun a => TM.mem_mul (coord_bound hz.1)
        (pt_mem _ m i a) (approx_mem hm hz.1 hk a j)
  change ‖L‖ ≤ _
  rw [← by_columns L]
  apply opNorm_le_of_sum_sq _ (by norm_num)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (D:ℝ)^2 by unfold D; positivity)
  simp only [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (fun j _ =>
    show M i j ^ 2 * (D:ℝ)^2 ≤ (entryBound m i j:ℝ)^2 by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2)).trans ?_
  linarith only [sum_bound m (patches m)]

end
end W4_CoupledCluster.CCBeH2RHFBranch.Precise
