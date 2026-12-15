import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopes
import Conjectures.CoupledCluster.CCBeH2AllERIs
import Conjectures.CoupledCluster.CCBeH2ContinuousBranchBridge
import Conjectures.CoupledCluster.CCBeH2ContinuousBranchTaylor
import Conjectures.CoupledCluster.CCBeH2ContinuousBranchChecks1
import Conjectures.CoupledCluster.CCBeH2ContinuousBranchChecks2
import Conjectures.CoupledCluster.CCBeH2ContinuousBranchChecks3

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace W4_CoupledCluster.CCBeH2ContinuousBranch

open Set Metric Function CCBeH2Integrals CCIntervalNorm CCLocalTopologyAndBranches
open CCBeH2N2TensorCert CCBeH2N2TensorCert.Insertion CCBeH2AllERIs
open CCBeH2RHFBranch hiding W
open CCBeH2ActiveBridge (pre)

noncomputable section

/-- Canonical RHF integrals in hartree, including the frozen 1a₁ contribution. -/
def beh2ActiveIntegralsReal (z : ℝ) : RealIntegrals :=
  ⟨beh2ActiveFockCore beh2_mixed_checks z, beh2ActiveERI beh2_mixed_checks z⟩

/-- Singles 0,1 and doubles 2,3,4,5 in the orientation of the determinant bridge. -/
def beh2ContinuousCCSD (z : ℝ) : E 6 → E 6 :=
  realPoly (beh2ActiveIntegralsReal z)

def W := neighborhood ×ˢ (univ : Set (E 6))

theorem beh2ContinuousCCSD_W_open : IsOpen W := isOpen_Ioo.prod isOpen_univ

theorem beh2ContinuousCCSD_tube_subset (i : Fin 30) :
    patch i ×ˢ closedBall (center i) (39/100) ⊆ W :=
  fun _ h => ⟨smoothDomain_subset (patch_subset i h.1), mem_univ _⟩

private theorem entry_smooth (k : Fin 27) :
    ContDiffOn ℝ 1 (fun z => entries (beh2ActiveIntegralsReal z) k) neighborhood := by
  cases k using Fin.addCases (m := 5) (n := 22) with
  | left j =>
    simp only [entries,Fin.append_left,beh2ActiveIntegralsReal]
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (beh2ActiveFockCore_smooth beh2_mixed_checks) _) _
  | right j =>
    simp only [entries,Fin.append_right,beh2ActiveIntegralsReal]
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
      (contDiffOn_pi.mp (beh2ActiveERI_smooth beh2_mixed_checks) _) _) _) _

private theorem term_smooth (p : Term) :
    ContDiffOn ℝ 1 (fun x : ℝ × E 6 =>
      p.eval (entries (beh2ActiveIntegralsReal x.1)) x.2) W := by
  induction p with
  | zero => exact contDiffOn_const
  | u j => exact (entry_smooth j).comp contDiffOn_fst (fun _ h => h.1)
  | c i => exact (contDiffOn_piLp 2).mp contDiffOn_snd i
  | plus _ _ h g => exact h.add g
  | times _ _ h g => exact h.mul g
  | minus _ h => exact h.neg

theorem beh2ContinuousCCSD_contDiffOn :
    ContDiffOn ℝ 1 (uncurry beh2ContinuousCCSD) W :=
  (contDiffOn_piLp 2).mpr fun j => term_smooth (jet j 0)

private theorem integrals_enclosed {z : ℝ} (hz : z ∈ neighborhood) :
    Cert.Enclosed z (entries (beh2ActiveIntegralsReal z)) := by
  intro k
  cases k using Fin.addCases (m := 5) (n := 22) with
  | left j =>
    simp only [entries,Cert.envelope,Fin.append_left]
    exact (beh2ActiveFockCore_envelope hz beh2_mixed_checks j).2
  | right j =>
    simp only [entries,Cert.envelope,Fin.append_right]
    exact (beh2ActiveERI_envelope hz beh2_mixed_checks j).2

private theorem pre_eq {k : ℕ} (e : E 6 ≃L[ℝ] E 6) (B : Deriv 6 k) (x) :
    pre e B x = e.symm (B x) := rfl

private theorem bounded {i : Fin 30} {z : ℝ} {v : Fin 27 → ℝ}
    (h : Cert.Checks i) (hz : z ∈ patch i) (hv : Cert.Enclosed z v) :
    BoundedAt (residual v) (center i) tubeMajorant := by
  obtain ⟨hl,hd,hb,h₂,h₃,h₄⟩ := Cert.projected_bounds h hz hv
  obtain ⟨e,he,_,_⟩ := approximate_inverse _ _ hd hl
  refine ⟨e,residual v (center i),pre e (realize slots2 (block v (center i) cols2)),
    pre e (realize slots3 (block v (center i) cols3)),
    pre e (realize slots4 (block v (center i) cols4)),?_,
    derivative_bound slots2_inj _ he hd hl tubeMajorant.hM₂ h₂,
    derivative_bound slots3_inj _ he hd hl tubeMajorant.hM₃ h₃,
    derivative_bound slots4_inj _ he hd hl tubeMajorant.hM₄ h₄,?_⟩
  · exact le_of_mul_le_mul_left ((inverse_le he hd _).trans hb) (sub_pos.mpr hl)
  · intro t
    rw [← expansion v (center i) t, ← he]
    simp only [map_add,map_smul,pre_eq,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]

open Cert in
private theorem all_checks (i : Fin 30) : Checks i := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29

theorem beh2ContinuousCCSD_boundedAt (i : Fin 30) (z : ℝ) (hz : z ∈ patch i) :
    BoundedAt (beh2ContinuousCCSD z) (center i) tubeMajorant :=
  bounded (all_checks i) hz (integrals_enclosed (smoothDomain_subset (patch_subset i hz)))

/-- The open overlapping patches give a single differentiable insertion branch
on the full closed interval, with the implicit derivative also on the overlaps. -/
theorem beh2_insertion_branch_unconditional :
    ∃ t : ℝ → E 6,
      CoveredRootBranch beh2ContinuousCCSD patch center (fun _ => 12/100) (fun _ => 39/100) t ∧
      ContDiffOn ℝ 1 t (Icc (250/100) (315/100)) ∧
      (∀ s ∈ ⋃ i, patch i, HasFDerivAt t
        (implicitBranchDerivative beh2ContinuousCCSD s (t s)) s) ∧
      ∀ s ∈ Icc (250/100) (315/100), beh2ContinuousCCSD s (t s) = 0 :=
  Insertion.branch beh2ContinuousCCSD_W_open beh2ContinuousCCSD_contDiffOn
    beh2ContinuousCCSD_tube_subset beh2ContinuousCCSD_boundedAt

end
end W4_CoupledCluster.CCBeH2ContinuousBranch
