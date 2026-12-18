import Conjectures.CoupledCluster.CCBeH2RHFCore
import Conjectures.CoupledCluster.CCBeH2RHFInner
import Conjectures.CoupledCluster.CCBeH2RHFJacobian
import Conjectures.CoupledCluster.CCBeH2RHFDefect

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

theorem beh2RHF_patchBounds (hMixed : Bank.MixedChecks) : PatchBounds := by
  intro m
  refine ⟨matCLM (Precise.pre m),fun z hz => ?_⟩
  exact ⟨fun _ hk => Precise.defect_le hMixed m hz hk,Precise.small hz.1 hMixed m⟩

theorem beh2RHF_branch (hMixed : Bank.MixedChecks) :
    CertifiedRootBranch beh2RHFResidual neighborhood 0 innerRadius outerRadius
      beh2RHFCoordinates ∧ ∀ z ∈ neighborhood, HasFDerivAt beh2RHFCoordinates
        (implicitBranchDerivative beh2RHFResidual z (beh2RHFCoordinates z)) z := by
  have hr : innerRadius < outerRadius := by norm_num [innerRadius,outerRadius]
  obtain ⟨u,hu,hd⟩ := global_C1_branch_of_isolated_roots hr isOpen_Ioo W_open
    outer_in_W beh2RHFResidual_smooth (by
      intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp (rhfPatch_cover.symm ▸ hz : z ∈ ⋃ i, rhfPatch i)
      obtain ⟨_,hp⟩ := beh2RHF_patchBounds hMixed i
      exact (hp z hi).root hz)
  have he : EqOn beh2RHFCoordinates u neighborhood := by
    intro z hz
    apply hu.unique z hz _ (closedBall_subset_closedBall hr.le (coordinates_mem hz))
    rw [beh2RHFCoordinates, dite_eq_left hz]
    have h := (minimum hz).choose_spec.2 (hu.mem z hz)
    change ‖beh2RHFResidual z _‖ ≤ ‖beh2RHFResidual z (u z)‖ at h
    rw [hu.zero z hz, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  refine ⟨⟨hr,hu.smooth.congr he, fun _ hz => coordinates_mem hz,?_,?_⟩,?_⟩
  · intro z hz
    rw [he hz,hu.zero z hz]
  · intro z hz v hv h
    rw [he hz]
    exact hu.unique z hz v hv h
  · intro z hz
    rw [he hz]
    exact (hd z hz).congr_of_eventuallyEq (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz))

theorem beh2RHFOrbitals_smoothOn (hMixed : Bank.MixedChecks) :
    ContDiffOn ℝ 1 (beh2RHFOrbitals hMixed) neighborhood := by
  let g : ℝ → ℝ × V := fun z => (z, beh2RHFCoordinates z)
  have hg : ContDiffOn ℝ 1 g neighborhood :=
    contDiffOn_id.prodMk (beh2RHF_branch hMixed).1.smooth
  have hm : MapsTo g neighborhood W := by
    intro z hz
    apply outer_in_W
    exact ⟨hz,closedBall_subset_closedBall (beh2RHF_branch hMixed).1.lt_radius.le (coordinates_mem hz)⟩
  change ContDiffOn ℝ 1 (uncurry C ∘ g) neighborhood
  exact C_smooth.comp hg hm

theorem beh2RHFOrbitals_smooth (hMixed : Bank.MixedChecks) :
    ContDiffOn ℝ 1 (beh2RHFOrbitals hMixed) (Ioo (24995/10000) (31505/10000)) :=
  (beh2RHFOrbitals_smoothOn hMixed).mono smoothDomain_subset

attribute [local irreducible] fockMO C beh2RHFCoordinates in
theorem beh2RHFOrbitals_canonical (hMixed : Bank.MixedChecks)
    {z : ℝ} (hz : z ∈ neighborhood) (a : AO) :
    fockMO z (beh2RHFOrbitals hMixed z) (rotationPair a).1 (rotationPair a).2 = 0 := by
  have h := congrArg (fun v : V => v a) ((beh2RHF_branch hMixed).1.zero z hz)
  simp only [beh2RHFResidual, WithLp.ofLp_toLp] at h
  unfold beh2RHFOrbitals
  exact h

theorem beh2RHFOrbitals_unique (hMixed : Bank.MixedChecks)
    {z : ℝ} (hz : z ∈ neighborhood) {κ : V} (hk : κ ∈ closedBall 0 outerRadius)
    (h : beh2RHFResidual z κ = 0) : C z κ = beh2RHFOrbitals hMixed z :=
  congrArg (C z) ((beh2RHF_branch hMixed).1.unique z hz κ hk h)

end
end W4_CoupledCluster.CCBeH2RHFBranch
