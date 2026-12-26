module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.RandomFields.LocalizedEnsemble

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/Screening/OutCap.lean (Apache-2.0). Imports narrowed. -/



namespace OAI

section
section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
namespace Coulomb

lemma pairPotential_nonneg_pointwise {m : ℕ} (x : Configuration m) : 0 ≤ pairPotential x := by
  unfold pairPotential
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> first | exact inv_nonneg.mpr (norm_nonneg _) | exact le_rfl

end Coulomb
end

end
end

end OAI
