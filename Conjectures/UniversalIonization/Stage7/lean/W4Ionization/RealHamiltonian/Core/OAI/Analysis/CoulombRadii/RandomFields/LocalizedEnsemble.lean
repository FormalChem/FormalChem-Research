/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/RandomFields/LocalizedEnsemble.lean (Apache-2.0). Imports narrowed. -/
import Mathlib
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.FieldAnalysis.RawThomasFermiEnergy
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.FormDomain.SortedCut
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.Localization.RadialCut

namespace OAI

section
section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
namespace Coulomb

def conditionalOutCost {J m k : ℕ} (S : Nuclei J) (ψ : H1Vector (m+k)) : ℝ :=
  outerKinetic ψ+sliceExpectation ψ (fun s x => pairPotential x-
    ∑ i : Fin m, coreScreenedField S (ψ.coreSlice s x).normalized (position x i))

lemma conditionalOutCost_weight_integrable {J m k : ℕ} (S : Nuclei J)
    (ψ : H1Vector (m+k)) (s : Spins m) :
    Integrable (fun x => mass (ψ.coreSlice s x)*(pairPotential x-
      ∑ i : Fin m, coreScreenedField S (ψ.coreSlice s x).normalized (position x i))) := by
  apply ((conditionalEnergy_weight_integrable S ψ s).sub
    (normalized_coreForm_weight_integrable S ψ s)).congr
  exact Eventually.of_forall (fun x => by
    simp only [Pi.sub_apply,conditionalEnergy_eq_screened]
    ring)

lemma form_eq_conditionalOutCost {J m k : ℕ} (S : Nuclei J) (ψ : H1Vector (m+k)) :
    form S ψ = sliceExpectation ψ (fun s x => form S (ψ.coreSlice s x).normalized)+conditionalOutCost S ψ := by
  rw [conditional_energy_identity]
  change outerKinetic ψ+sliceExpectation ψ (conditionalEnergy S ψ)=_
  have H : sliceExpectation ψ (conditionalEnergy S ψ) =
      sliceExpectation ψ (fun s x => form S (ψ.coreSlice s x).normalized)+
      sliceExpectation ψ (fun s x => pairPotential x-
        ∑ i : Fin m, coreScreenedField S (ψ.coreSlice s x).normalized (position x i)) := by
    rw [← sliceExpectation_add ψ _ _ (normalized_coreForm_weight_integrable S ψ)
      (conditionalOutCost_weight_integrable S ψ)]
    congr 1
    funext s x
    rw [conditionalEnergy_eq_screened]
    ring
  rw [H]
  unfold conditionalOutCost
  ring

end Coulomb
end

end
end

end OAI
