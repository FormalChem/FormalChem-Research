import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7Compression
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7InterpOutput
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7InterpInput
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7InterpIntegral

namespace W4Ionization.Unconditional
open HeSpatial
open scoped InnerProductSpace

/-- Integrate the split channel bound to obtain the first moment on the
weighted domain of the parity multiplier. -/
theorem channel_interpolation (φ : Wave) (h : Good φ) (w : Orb) (hw : wt w) :
    Ucost 1 2 φ (Q₀Z 2 w) ≤ 2 * Tφ 2 φ * (⟪w,rootB w⟫_ℂ).re :=
  interpolation_of_square φ h (channel_compression φ h) w hw

end W4Ionization.Unconditional
