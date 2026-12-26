module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Square
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Residual
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Interpolation
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Tangent

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open RealHamiltonian HeSpatial
open scoped InnerProductSpace

attribute [local irreducible] qZ E Vcost Ucost corr nuc1 gradSq

/-- Project the inverse multiplier only in the channels. In the linear term
the projection transfers to the already orthogonal valence orbital. -/
theorem tri_reduction (φ : Wave) (u : H1) (h : Good φ) (hu : Represents u φ)
    (η : TriH) (f : OrbH) (hr : remOrth 2 u η) (hf : perpZ 2 (v1 f)) :
    gradSq f / 2 - 2 * Tφ 2 φ * corr (v1 f) +
      (-(9269/3200 : ℝ) - E 2 2) * ‖v3 η‖^2 ≤ qZ 2 (addUp u f + η) := by
  let w := invB (v1 f)
  obtain ⟨hw, hroot, _⟩ := parity_multipliers (v1 f)
  have hs := tri_square φ u h hu η f (Q₀Z 2 w) hr hf
    (Q₀Z_perp (by norm_num) w) (HeReflection.Q_wt hw)
  rw [Q₀Z_selfAdjoint, hf.fixed] at hs
  have hi := channel_interpolation φ h w hw
  change rootB w = v1 f at hroot
  rw [hroot] at hi
  have hn : gradSq f / 2 - 2 * Tφ 2 φ * nuc1 (v1 f) ≤
      h1Z 2 f - Vcost (residualZ 2 φ) (v1 f) / 2 := by
    obtain ⟨_, hc⟩ := h.1.coreBound
    rw [h1Z, Tφ, Nat.cast_ofNat, he_residual_mass hc]
    linarith only [residual_coulomb φ h f]
  refine le_trans ?_ hs
  linarith only [hn, hi, invB_gain φ f]

end AtomicIonization.Unconditional
