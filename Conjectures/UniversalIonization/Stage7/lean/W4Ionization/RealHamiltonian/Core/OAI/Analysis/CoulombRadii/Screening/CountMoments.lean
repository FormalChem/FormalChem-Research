/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/Screening/CountMoments.lean (Apache-2.0). Imports narrowed. -/
import Mathlib
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.Localization.ConfigSupported
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.Localization.RadialCut

namespace OAI

section
section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
namespace Coulomb

def outLabelCount {n : ℕ} (p : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if p i=0 then 1 else 0

end Coulomb
end

end
end

end OAI
