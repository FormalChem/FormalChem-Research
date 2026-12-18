import Conjectures.CoupledCluster.CCN2ContinuousBranchBridge
import Conjectures.CoupledCluster.CCN2ContinuousBranchBank

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Set Metric CCLocalTopologyAndBranches
open CCN2RHFBranch (n2ActiveIntegralsR)
open CCN2ActiveBridge (mo n2CCD)

noncomputable section

def n2DissociationBranch : ℝ → E 51 := Classical.choose (assemble patch_certified)

private theorem branch_spec : Branch n2DissociationBranch :=
  Classical.choose_spec (assemble patch_certified)

/-- Uniform preconditioner loss and projected derivative bounds. The
second derivative here is the tensor before division by two. -/
theorem n2_patch_bounds (i : Patch) {R : ℝ} (h : R ∈ patch i) :
    let d := certificate i
    let I := n2ActiveIntegralsR R
    ‖matCLM (1 - d.pre * (n2LinMat I + n2QuadJac I (center i)))‖ ≤ 44/100 ∧
    ‖matCLM d.pre (n2CCD_R I (center i))‖ ≤ (1-44/100)*(14/1000) ∧
    ‖matCLM (d.pre * n2QuadTensor I)‖ ≤ (1-44/100)*(81/4) ∧
    2 * tubeMajorant.β₀ * tubeMajorant.M₂ = 567/1000 := by
  obtain ⟨ha,hb⟩ := patch_certified i
  have hm := model_holds i h (n2ParamVec (n2ActiveIntegralsR R))
    fun j => (CCN2RHFBranch.n2Param_env (patch_subset i h) j).2
  dsimp only
  rw [n2CCD_R_eq_n2RealPoly]
  refine ⟨Cert.jacobian_bound ha hb hm, (Cert.source_bound ha hb (by decide) hm).trans ?_,
    (Cert.hessian_bound ha hb hm).trans ?_, ?_⟩
  all_goals norm_num [tubeMajorant, majorant]

theorem n2_patch_majorant (i : Patch) {R : ℝ} (h : R ∈ patch i) :
    BoundedAt (n2CCD_R (n2ActiveIntegralsR R)) (center i) tubeMajorant :=
  patch_majorant i (patch_certified i).1 (patch_certified i).2 R h

theorem n2_dissociation_branch_smoothAt {R : ℝ} (h : R ∈ ⋃ i, patch i) :
    ContDiffAt ℝ 1 n2DissociationBranch R :=
  branch_spec.1.smooth.contDiffAt
    ((isOpen_iUnion fun i : Patch => (show IsOpen (patch i) from isOpen_Ioo)).mem_nhds h)

theorem n2_dissociation_branch_derivative {R : ℝ} (h : R ∈ ⋃ i, patch i) :
    HasFDerivAt n2DissociationBranch
      (implicitBranchDerivative equations R (n2DissociationBranch R)) R :=
  branch_spec.2.2.1 R h

/-- The oriented 103-determinant equations have a C¹ root throughout the stretch.
The inner and outer radii refer to the same 51-dimensional Euclidean norm.
All charts containing R certify the same root, including at mesh boundaries. -/
theorem n2_dissociation_branch_unconditional :
    ContDiffOn ℝ 1 n2DissociationBranch (Icc (190/100) (250/100)) ∧
    ∀ R ∈ Icc (190/100:ℝ) (250/100),
      n2CCD_R (n2ActiveIntegralsR R) (n2DissociationBranch R) = 0 ∧
      (∃ i, R ∈ patch i) ∧
      ∀ i, R ∈ patch i →
        ‖n2DissociationBranch R - center i‖ ≤ 2/100 ∧
        (∀ t : E 51, ‖t - center i‖ ≤ 7/100 →
          n2CCD_R (n2ActiveIntegralsR R) t = 0 → t = n2DissociationBranch R) ∧
        ∀ t : E 51, 2/100 < ‖t - center i‖ → ‖t - center i‖ ≤ 7/100 →
          n2CCD_R (n2ActiveIntegralsR R) t ≠ 0 := by
  refine ⟨branch_spec.2.1, fun R hR =>
    ⟨branch_spec.2.2.2 R hR, mem_iUnion.mp (cover hR), fun i hi => ?_⟩⟩
  have h := branch_spec.1.onChart i
  have hb := mem_closedBall_iff_norm.mp (h.mem R hi)
  have hu (t : E 51) (ht : ‖t - center i‖ ≤ 7/100) :=
    h.unique R hi t (mem_closedBall_iff_norm.mpr ht)
  refine ⟨hb, hu, fun t hl hr hz => ?_⟩
  rw [hu t hr hz] at hl
  exact hl.not_ge hb

/-- Both the quantized and the real-integral root lie within 5 · 10⁻⁸
of one independently certified centre at R = 2.068 bohr. -/
theorem n2_dissociation_branch_consistent_2068_tight (t_bridge : E 51)
    (ht : n2CCD mo t_bridge = 0) (hn : ‖t_bridge‖ < 40/100) :
    ‖n2DissociationBranch (2068/1000) - t_bridge‖ ≤ 1/10000000 :=
  point_control algebra20 bounds20 branch_spec t_bridge ht hn

theorem n2_dissociation_branch_consistent_2068 (t_bridge : E 51)
    (ht : n2CCD mo t_bridge = 0) (hn : ‖t_bridge‖ < 40/100) :
    ‖n2DissociationBranch (2068/1000) - t_bridge‖ ≤ 1/1000000 :=
  (n2_dissociation_branch_consistent_2068_tight t_bridge ht hn).trans (by norm_num)

end

end W4_CoupledCluster.CCN2ContinuousBranch
