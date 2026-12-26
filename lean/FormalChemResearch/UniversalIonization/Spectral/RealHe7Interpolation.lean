module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Compression
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7InterpOutput
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7InterpInput
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7InterpIntegral

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open HeSpatial
open scoped InnerProductSpace

/-- Integrate the split channel bound to obtain the first moment on the
weighted domain of the parity multiplier. -/
theorem channel_interpolation (φ : Wave) (h : Good φ) (w : Orb) (hw : wt w) :
    Ucost 1 2 φ (Q₀Z 2 w) ≤ 2 * Tφ 2 φ * (⟪w,rootB w⟫_ℂ).re :=
  interpolation_of_square φ h (channel_compression φ h) w hw

end AtomicIonization.Unconditional
