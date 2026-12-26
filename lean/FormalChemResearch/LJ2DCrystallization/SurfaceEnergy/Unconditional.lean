module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.FinalUnconditionalTheorem
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.ExactShells
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.SurfaceEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LJBochnerKernel LJStage4 LJMod36Operators
open LJMod36PoissonDeriv (aStar ℓ)
open LJMod36Spectral (Node)
open LJEwaldConstants (CposVal CnegVal)

namespace LJStage5

/-- One strict certificate realizes both shell equalities and the Fourier
    representation of the cut for every finite lattice patch. -/
theorem lj2d_proposition_s :
    ∃ cert : StrictCertificate,
      (∀ (n : Node) (x : Point2), ‖x‖ ^ 2 = (n.val : ℝ) * aStar ^ 2 →
        f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • x) = ljPotential ‖x‖) ∧
      (∀ (d : Site) (ξ : Point2), ‖ξ‖ = ‖LJA2ThetaPoisson.unitA2Vec d‖ →
        fhat_LJ CposVal CnegVal cert.z ξ = 0) ∧
      (∀ (n : Node) (ξ : Point2), ‖ξ‖ ^ 2 = 4 * (n.val : ℝ) / (3 * aStar ^ 2) →
        fhat_LJ CposVal CnegVal cert.z (ℓ • ξ) = 0) ∧
      (∀ T : Finset Site, cut T = 1 / 2 * ∫ ξ : Point2, fhat_LJ CposVal CnegVal cert.z ξ *
        ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ
          (ℓ⁻¹ • patch T i - ℓ⁻¹ • patch T j) ξ)) := by
  obtain ⟨z, hs, hint, hn, hinv, hm, hstrict, hgap⟩ :=
    FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate
  let cert : StrictCertificate := ⟨z, hs, hint, hn, hinv, hm, hstrict, hgap⟩
  exact ⟨cert, primal_node cert, dual_lattice cert, physical_dual_node cert, spectral_cut cert⟩

end LJStage5
