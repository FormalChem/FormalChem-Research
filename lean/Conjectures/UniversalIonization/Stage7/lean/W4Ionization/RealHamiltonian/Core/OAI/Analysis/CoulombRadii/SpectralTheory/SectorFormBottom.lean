/- Excerpt from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/SpectralTheory/SectorFormBottom.lean (Apache-2.0). Only the sector bottom definition is needed here. -/
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.FieldAnalysis.Space

namespace OAI.Coulomb

noncomputable def sectorFormBottom {M : ℕ} (S : Nuclei M) (n : ℕ) : EReal :=
  sInf {e : EReal | ∃ ψ : H1Vector n, Antisymmetric ψ ∧ mass ψ = 1 ∧ e = (form S ψ : EReal)}

end OAI.Coulomb
