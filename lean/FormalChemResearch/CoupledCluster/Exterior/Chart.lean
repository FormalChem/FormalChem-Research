module

public import FormalChemResearch.CoupledCluster.Exterior.Coordinates

@[expose] public section
namespace FormalChemResearch.CoupledCluster.Exterior.Chart
open Cartan Ordered MvPolynomial

theorem z412_dimension_transport :
    CCSD.krullDim (ccdZeroLocus 4 8) = zeroDim z412ZeroLocus := by
  let e := (ccdCoordinates ℂ).trans (LinearEquiv.funCongrLeft ℂ ℂ (excIndexEquiv 4 8).symm)
  have him : e '' (flatten412 '' z412ZeroLocus) = ccdZeroLocus 4 8 := by
    rw [flatten412_image_z412ZeroLocus]
    ext x
    obtain ⟨t,rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image, mem_ccdZeroLocus_iff]
    have h : e t ∘ excIndexEquiv 4 8 = ccdCoordinates ℂ t := by
      funext i
      change ccdCoordinates ℂ t ((excIndexEquiv 4 8).symm (excIndexEquiv 4 8 i)) = _
      rw [Equiv.symm_apply_apply]
    rw [h, Projection.cover.forall]
    change (∀ i, bridgeQuadrics (fun j => t (Fin.ofNat 168 j)) i = 0) ↔ _
    simp only [bridgeQuadrics_eq_ccdQuad]
    have ht : (fun j : Fin 168 => t (Fin.ofNat 168 j.val)) = t := by
      funext j; simp [Fin.ofNat, Nat.mod_eq_of_lt j.isLt]
    rw [ht]
  rw [← him, Incidence.krullDim_linearEquiv_image]
  rfl
end FormalChemResearch.CoupledCluster.Exterior.Chart
